import TimeScales.Systems.SelfAdjoint.Jacobi
import Mathlib.Algebra.Order.Star.Real

/-! A counterexample to the necessity direction of Bohner and Peterson 5.57
with the endpoint domain in their Definition 5.56. -/

open Set Filter Topology
namespace TimeScale.Systems.Jacobi557
noncomputable section

def scale : TimeScale :=
  ⟨Icc 0 1 ∪ {2}, isClosed_Icc.union isClosed_singleton, ⟨2, Or.inr rfl⟩⟩

private theorem mem_scale {t : ℝ} : t ∈ scale ↔ (0 ≤ t ∧ t ≤ 1) ∨ t = 2 := Iff.rfl
private theorem one_mem : (1 : ℝ) ∈ scale := Or.inl ⟨by norm_num, le_rfl⟩
private theorem two_mem : (2 : ℝ) ∈ scale := Or.inr rfl
private theorem before {t : ℝ} (ht : t ∈ scale) (h : t < 2) : t ∈ scale.kappa :=
  scale.mem_kappa_of_lt ht two_mem h

theorem sigma_one : scale.σ 1 = 2 := by
  rw [scale.sigma_eq_sInf ⟨2, two_mem, by norm_num⟩]
  have h : {s : ℝ | s ∈ scale ∧ 1 < s} = {2} := by
    ext s
    change (s ∈ scale ∧ 1 < s) ↔ s = 2
    rw [mem_scale]
    constructor
    · rintro ⟨h, hs⟩
      exact h.resolve_left fun hi ↦ hs.not_ge hi.2
    · rintro rfl; exact ⟨Or.inr rfl, by norm_num⟩
  simp [h]

private theorem two_excluded : (2 : ℝ) ∉ scale.kappa := by
  have hrs : scale.IsRightScattered 1 := ⟨one_mem, by rw [sigma_one]; norm_num⟩
  have hleft := scale.isLeftScattered_sigma_of_isRightScattered hrs
  rw [sigma_one] at hleft
  intro h
  apply h.2
  refine ⟨⟨two_mem, ?_⟩, fun hd ↦ hleft.2.ne hd.2.1⟩
  intro s hs
  rcases mem_scale.mp hs with hi | rfl
  · linarith [hi.2]
  · rfl

private theorem kappa_le {t : ℝ} (ht : t ∈ scale.kappa) : t ≤ 1 := by
  rcases mem_scale.mp ht.1 with hi | rfl
  · exact hi.2
  · exact (two_excluded ht).elim

private theorem zero_mem : (0 : ℝ) ∈ scale := Or.inl ⟨le_rfl, by norm_num⟩
private theorem one_k : (1 : ℝ) ∈ scale.kappa := before one_mem (by norm_num)

theorem leftDense_one : scale.IsLeftDense 1 := by
  apply (scale.isLeftDense_iff one_mem).2
  intro ε hε
  refine ⟨1 - min ε 1 / 2, Or.inl ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    have := lt_min hε (show (0:ℝ) < 1 by norm_num) <;>
    linarith [min_le_left ε 1, min_le_right ε 1]

private theorem sigma_before {t : ℝ} (ht : t ∈ scale) (hlt : t < 1) : scale.σ t = t := by
  apply le_antisymm _ (scale.le_sigma t)
  by_contra! h
  let s := (t + min (scale.σ t) 1) / 2
  have hmid := lt_min h hlt
  have ht0 : 0 ≤ t := by rcases mem_scale.mp ht with hi | rfl <;> grind
  have hs : s ∈ scale := Or.inl ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [min_le_right (scale.σ t) 1]⟩
  have := scale.sigma_le_of_lt hs (show t < s by dsimp [s]; linarith)
  dsimp [s] at this
  linarith [min_le_left (scale.σ t) 1]

abbrev Mat := Matrix Unit Unit ℝ
def diag (r : ℝ) : Mat := Matrix.diagonal (fun _ ↦ r)

private theorem diag_mul (r s : ℝ) : diag r * diag s = diag (r*s) := by
  simp [diag, Matrix.diagonal_mul_diagonal]
private theorem diag_zero : diag 0 = 0 := by simp [diag]
private theorem diag_one : diag 1 = 1 := by ext i j; cases i; cases j; simp [diag]
private theorem diag_inv {r : ℝ} (hr : r ≠ 0) : (diag r)⁻¹ = diag r⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [diag_mul, inv_mul_cancel₀ hr, diag_one]
private theorem diag_unit {r : ℝ} (hr : r ≠ 0) : IsUnit (diag r) := by
  exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ ↦ isUnit_iff_ne_zero.mpr hr)
private theorem diag_pos (r : ℝ) : (diag r).PosDef ↔ 0 < r := by
  change (Matrix.diagonal (fun _ : Unit ↦ r)).PosDef ↔ _
  exact ⟨fun h ↦ Matrix.posDef_diagonal_iff.mp h (), fun h ↦ Matrix.PosDef.diagonal (fun _ ↦ h)⟩

def p (t : ℝ) : ℝ := if t = 1 then -2 else 1
def P (t : ℝ) : Mat := diag (p t)
abbrev Q : ℝ → Mat := 0

private theorem p_ne (t : ℝ) : p t ≠ 0 := by unfold p; split <;> norm_num

/-- A single exceptional value at the right scattered point 1 preserves rd-continuity. -/
private theorem rd_spike {E : Type*} [TopologicalSpace E] (f : ℝ → E) (c : E)
    (h : ∀ s, s ≠ 1 → f s = c) : scale.IsRdContinuous f := by
  have away {t : ℝ} (ht : t ≠ 1) : ∀ᶠ s in 𝓝 t, f s = c :=
    (eventually_ne_nhds ht).mono fun s hs ↦ h s hs
  constructor
  · intro t _ hσ
    have ht : t ≠ 1 := by rintro rfl; rw [sigma_one] at hσ; norm_num at hσ
    exact continuousWithinAt_const.congr_of_eventuallyEq
      ((away ht).filter_mono nhdsWithin_le_nhds) (h t ht)
  · intro t _
    refine ⟨c, tendsto_const_nhds.congr' ?_⟩
    by_cases ht : t = 1
    · subst t
      filter_upwards [self_mem_nhdsWithin] with s hs using (h s (ne_of_lt hs.2)).symm
    · filter_upwards [(away ht).filter_mono nhdsWithin_le_nhds] with s hs using hs.symm

theorem coefficients : SAHyp scale P Q := by
  refine ⟨rd_spike P (diag 1) (fun s hs ↦ by simp [P, p, hs]),
    scale.isRdContinuous_const 0,
    rd_spike _ ((diag 1)⁻¹) (fun s hs ↦ by simp [P, p, hs]), ?_, ?_,
    fun t _ ↦ diag_unit (p_ne t)⟩
  · intro t _; exact Matrix.isHermitian_diagonal _
  · intro t _; exact Matrix.isHermitian_zero

/-- A continuous real extension of the normalized scalar principal solution. -/
def x (s : ℝ) := s - (3/2) * max (s-1) 0
def X (s : ℝ) := diag (x s)
private theorem x_before {s : ℝ} (hs : s ≤ 1) : x s = s := by
  simp [x, max_eq_right (sub_nonpos.mpr hs)]

private theorem x_deriv {t : ℝ} (ht : t ∈ scale.kappa) :
    scale.HasDeltaDerivAt x (p t)⁻¹ t := by
  rcases (kappa_le ht).lt_or_eq with h | rfl
  · simp only [p, ite_eq_right h.ne, inv_one]
    apply (scale.hasDeltaDerivAt_id t).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs
      exact (x_before hs.le).symm
    · rw [sigma_before ht.1 h]; exact (x_before h.le).symm
  · apply (scale.hasDeltaDerivAt_iff_of_isRightScattered
      (show scale.IsRightScattered 1 from ⟨one_mem, by rw [sigma_one]; norm_num⟩)).2
    constructor
    · apply Continuous.continuousWithinAt
      unfold x
      fun_prop
    · norm_num [p, x, TimeScale.μ, sigma_one, smul_eq_mul]

private theorem X_deriv {t : ℝ} (ht : t ∈ scale.kappa) :
    HasMDerivAt scale X (diag (p t)⁻¹) t := by
  intro i j; cases i; cases j
  simpa [X, diag] using x_deriv ht

private theorem quasi_one {t : ℝ} (ht : t ∈ scale.kappa) : quasi scale P X t = 1 := by
  rw [quasi, (X_deriv ht).mDeriv_eq ht, P, diag_mul, mul_inv_cancel₀ (p_ne t), diag_one]

theorem explicit_solution : IsSASolution scale P Q X := by
  have hq {t : ℝ} (ht : t ∈ kappa2 scale) : HasMDerivAt scale (quasi scale P X) 0 t :=
    (hasMDerivAt_const (1 : Mat)).congr_kappa2 ht fun _ hs ↦ (quasi_one hs).symm
  refine ⟨⟨fun _ ht ↦ (X_deriv ht).mdiffAt, continuousOn_const.congr (fun _ ht ↦ quasi_one ht),
    fun _ ht ↦ (hq ht).mdiffAt, ⟨0, scale.isRdContinuous_const 0,
    fun _ ht ↦ (hq ht).mDeriv_eq ht.1⟩⟩, ?_⟩
  intro t ht
  simp [LM, (hq ht).mDeriv_eq ht.1, Q]

theorem principal_eq {t : ℝ} (ht : t ∈ scale) : principalSol scale P Q 0 t = X t := by
  have hk := before zero_mem (by norm_num)
  obtain ⟨hsol, hval, hder⟩ := principalSol_spec coefficients hk
  apply hsol.eq_of_eq coefficients explicit_solution hk _ _ t ht
  · rw [hval]; norm_num [X, x, diag_zero]
  · rw [hder, (X_deriv hk).mDeriv_eq hk, P, diag_inv (p_ne 0)]

def D (t : ℝ) : Mat :=
  principalSol scale P Q 0 t * (principalSol scale P Q 0 (scale.σ t))⁻¹ * (P t)⁻¹

theorem endpoint_value : D 1 = diag (-1) := by
  rw [D, sigma_one, principal_eq one_mem, principal_eq two_mem]
  have h1 : X 1 = diag 1 := by norm_num [X, x]
  have h2 : X 2 = diag (1/2) := by norm_num [X, x]
  have hp : P 1 = diag (-2) := by norm_num [P, p]
  rw [h1, h2, hp, diag_inv (by norm_num : (1/2 : ℝ) ≠ 0),
    diag_inv (by norm_num : (-2 : ℝ) ≠ 0), diag_mul, diag_mul]
  norm_num

theorem corrected_disconjugacy : IsDisconjugateM scale P Q 0 1 := by
  constructor
  · intro t ht hpos hle
    rw [principal_eq ht, X, x_before hle]
    exact diag_unit hpos.ne'
  · intro t ht hpos hlt
    rw [sigma_before ht hlt, principal_eq ht, X, x_before hlt.le, P,
      diag_inv hpos.ne', diag_inv (p_ne t), diag_mul, diag_mul]
    simp [p, hlt.ne, mul_inv_cancel₀ hpos.ne', diag_pos]

/-- The test domain (a,b]^κ drops b precisely when b is left scattered in the
interval. Here a < b and all points under consideration belong to the ambient scale. -/
def Printed556 (T : TimeScale) (A B : ℝ → Mat) (a b : ℝ) : Prop :=
  (∀ t ∈ T, a < t → t ≤ b → IsUnit (principalSol T A B a t)) ∧
  ∀ t ∈ T, a < t → t ≤ b → (t < b ∨ T.IsLeftDense b) →
    (principalSol T A B a t * (principalSol T A B a (T.σ t))⁻¹ * (A t)⁻¹).PosDef

theorem counterexample :
    SAHyp scale P Q ∧ (0 : ℝ) ∈ scale ∧ (1 : ℝ) ∈ scale.kappa ∧ (0 : ℝ) < 1 ∧
    scale.IsLeftDense 1 ∧ scale.σ 1 = 2 ∧
    IsPosDefFunctional scale P Q 0 1 ∧ D 1 = diag (-1) ∧ ¬ Printed556 scale P Q 0 1 := by
  refine ⟨coefficients, zero_mem, one_k, by norm_num, leftDense_one, sigma_one,
    isPosDefFunctional_of_isDisconjugateM coefficients zero_mem one_k (by norm_num) corrected_disconjugacy,
    endpoint_value, ?_⟩
  intro h
  have he : (D 1).PosDef := h.2 1 one_mem (by norm_num) le_rfl (Or.inr leftDense_one)
  rw [endpoint_value, diag_pos] at he
  norm_num at he

#print axioms coefficients
#print axioms principal_eq
#print axioms corrected_disconjugacy
#print axioms endpoint_value
#print axioms counterexample
end
end TimeScale.Systems.Jacobi557
