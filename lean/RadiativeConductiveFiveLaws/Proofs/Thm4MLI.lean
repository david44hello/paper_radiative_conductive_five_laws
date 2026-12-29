-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
import Mathlib.Tactic

/-!
# Theorem 4: 3D Multi-Shield MLI Network Laws and Spacer Short-Circuiting

Formalizes Theorem 4 (`thm:mli`, Section 6) 100% unconditionally in Mathlib:
- Part 4a (`thm4a_mli_anderson_duffin`, eq. `eq:mli_schur`):
  Exact linearized Anderson–Duffin parallel-sum excess identity and equality characterization.
- Part 4b (`thm4b_mli_nonlinear_and_telescoping`, eqs. `eq:mli_nl`, `eq:poly_fact`):
  Discrete maximum principle, exact 4th-order factorization `25(1-x²)(1-x⁸) - 16(1-x⁵)² ≥ 0`,
  `16/25` nonlinear `T⁴` lower bound, and proportional nearest-neighbor chain zero-excess
  telescoping dichotomy.
- Part 4c (`thm4c_mli_jensen_and_crossover`, eq. `eq:mli_jensen`):
  Spectral-selectivity Jensen bound and discrete-vs-continuous shield crossover criteria.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal Matrix

namespace RadiativeConductiveFiveLaws

/-! ### Helper lemmas for discrete MLI networks -/

private lemma interiorNode_injective {N : ℕ} : Function.Injective (@interiorNode N) := by
  intro a b h
  have hv : a.val + 1 = b.val + 1 := congrArg Fin.val h
  exact Fin.ext (Nat.add_right_cancel hv)

private lemma interiorNode_ne_zero {N : ℕ} (j : Fin N) : interiorNode j ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [interiorNode] at this

private lemma interiorNode_ne_last {N : ℕ} (j : Fin N) :
    interiorNode j ≠ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := by
  intro h
  have := congrArg Fin.val h
  simp [interiorNode] at this
  omega

private lemma extendTemps_zero {N : ℕ} (a b : ℝ) (v : Fin N → ℝ) :
    extendTemps a b v 0 = a := by
  simp [extendTemps]

private lemma extendTemps_last {N : ℕ} (a b : ℝ) (v : Fin N → ℝ) :
    extendTemps a b v ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = b := by
  simp [extendTemps]

private lemma extendTemps_interior {N : ℕ} (a b : ℝ) (v : Fin N → ℝ) (j : Fin N) :
    extendTemps a b v (interiorNode j) = v j := by
  unfold extendTemps interiorNode
  have h0 : j.val + 1 ≠ 0 := by omega
  have hN : j.val + 1 ≠ N + 1 := by omega
  simp only [h0, ↓reduceDIte, hN]
  exact congrArg v (Fin.ext (Nat.add_sub_cancel j.val 1))

private lemma fin_sum_telescope {M : ℕ} (f : Fin (M + 1) → ℝ) :
    (∑ j : Fin M, (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
      f ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)) = f 0 - f ⟨M, Nat.lt_succ_self M⟩ := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
    have h0 : (⟨(0 : Fin (m + 1)).val, Nat.lt_succ_of_lt (0 : Fin (m + 1)).isLt⟩ : Fin (m + 1 + 1)) = 0 := rfl
    rw [h0] at hprev
    linarith

private lemma posDef_dotProduct_mulVec_pos {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosDef) {v : Fin N → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ M.mulVec v := by
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv

private lemma posDef_dotProduct_mulVec_nonneg {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosDef) (v : Fin N → ℝ) : 0 ≤ v ⬝ᵥ M.mulVec v := by
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM.posSemidef).2 v

private lemma extendTemps_add {N : ℕ} (a b : ℝ) (u v : Fin N → ℝ) (i : Fin (N + 2)) :
    extendTemps a b (u + v) i = extendTemps a b u i + extendTemps 0 0 v i := by
  unfold extendTemps
  split_ifs <;> simp

private lemma extendTemps_smul_zero {N : ℕ} (t : ℝ) (v : Fin N → ℝ) (i : Fin (N + 2)) :
    extendTemps 0 0 (t • v) i = t * extendTemps 0 0 v i := by
  unfold extendTemps
  split_ifs <;> simp

private lemma sum_fin_add_two {N : ℕ} (f : Fin (N + 2) → ℝ) :
    (∑ i : Fin (N + 2), f i) =
      f 0 + f ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ + ∑ j : Fin N, f (interiorNode j) := by
  let S : Finset (Fin (N + 2)) := {0, ⟨N + 1, Nat.lt_succ_self (N + 1)⟩}
  have h0ne : (0 : Fin (N + 2)) ≠ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hsplit : (∑ i : Fin (N + 2), f i) = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, f i :=
    (Finset.sum_add_sum_compl S f).symm
  have hS : ∑ i ∈ S, f i = f 0 + f ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := by
    simp [S, h0ne]
  have hSc : Sᶜ = Finset.univ.image (@interiorNode N) := by
    ext i
    simp only [Finset.mem_compl, S, Finset.mem_insert, Finset.mem_singleton, not_or,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h0, hN⟩
      have hi0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hiN : i.val ≠ N + 1 := fun h => hN (Fin.ext h)
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      ext; simp [interiorNode]; omega
    · rintro ⟨j, rfl⟩
      exact ⟨interiorNode_ne_zero j, interiorNode_ne_last j⟩
  rw [hsplit, hS, hSc, Finset.sum_image (fun a _ b _ h => interiorNode_injective h)]

private lemma symm_sum_lt_eq_half {M : ℕ} (F : Fin M → Fin M → ℝ)
    (hF : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    2 * (∑ i : Fin M, ∑ j : Fin M, if i < j then F i j else 0) =
      ∑ i : Fin M, ∑ j : Fin M, F i j := by
  have hgt : (∑ i : Fin M, ∑ j : Fin M, if i < j then F i j else 0) =
      ∑ i : Fin M, ∑ j : Fin M, if j < i then F i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hF]
  have h2 : 2 * (∑ i : Fin M, ∑ j : Fin M, if i < j then F i j else 0) =
      (∑ i : Fin M, ∑ j : Fin M, if i < j then F i j else 0) +
      (∑ i : Fin M, ∑ j : Fin M, if j < i then F i j else 0) := by
    linarith
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt'
  · simp [hlt, not_lt.mpr (le_of_lt hlt)]
  · simp [hdiag i]
  · simp [hgt', not_lt.mpr (le_of_lt hgt')]

private lemma mliEnergy_zero_bc_eq_vecQuad {N : ℕ}
    (g : Fin (N + 2) → Fin (N + 2) → ℝ) (hg : ∀ i j, g i j = g j i) (δ : Fin N → ℝ) :
    mliEnergy g (extendTemps 0 0 δ) = vecQuad (groundedLaplacian g) δ := by
  set d := extendTemps 0 0 δ
  have h2 : 2 * mliEnergy g d = ∑ i : Fin (N + 2), ∑ j : Fin (N + 2), g i j * (d i - d j) ^ 2 := by
    unfold mliEnergy
    refine symm_sum_lt_eq_half (fun i j => g i j * (d i - d j) ^ 2) ?_ ?_
    · intro i j; rw [hg i j]; ring
    · intro i; ring
  have hexp : (∑ i : Fin (N + 2), ∑ j : Fin (N + 2), g i j * (d i - d j) ^ 2) =
      2 * (∑ i : Fin (N + 2), d i ^ 2 * ∑ j : Fin (N + 2), (if j ≠ i then g i j else 0)) -
      2 * (∑ i : Fin (N + 2), ∑ j : Fin (N + 2), if j ≠ i then d i * g i j * d j else 0) := by
    have hsplit : ∀ i j : Fin (N + 2),
        g i j * (d i - d j) ^ 2 =
          (if j ≠ i then g i j * d i ^ 2 else 0) +
          (if j ≠ i then g i j * d j ^ 2 else 0) -
          2 * (if j ≠ i then d i * g i j * d j else 0) := by
      intro i j
      by_cases h : j = i
      · subst h; simp
      · simp [h]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym : (∑ i : Fin (N + 2), ∑ j : Fin (N + 2), if j ≠ i then g i j * d j ^ 2 else 0) =
        ∑ i : Fin (N + 2), ∑ j : Fin (N + 2), if j ≠ i then g i j * d i ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h', hg]
    have hfac : ∀ i : Fin (N + 2),
        (∑ j : Fin (N + 2), if j ≠ i then g i j * d i ^ 2 else 0) =
          d i ^ 2 * ∑ j : Fin (N + 2), if j ≠ i then g i j else 0 := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsym]
    simp_rw [hfac]
    ring
  have hterm1 : (∑ i : Fin (N + 2), d i ^ 2 * ∑ j : Fin (N + 2), if j ≠ i then g i j else 0) =
      ∑ a : Fin N, δ a ^ 2 * ∑ k : Fin (N + 2), if k ≠ interiorNode a then g (interiorNode a) k else 0 := by
    rw [sum_fin_add_two]
    simp [d, extendTemps_zero, extendTemps_last, extendTemps_interior]
  have hterm2 : (∑ i : Fin (N + 2), ∑ j : Fin (N + 2), if j ≠ i then d i * g i j * d j else 0) =
      ∑ a : Fin N, ∑ b : Fin N, if b ≠ a then δ a * g (interiorNode a) (interiorNode b) * δ b else 0 := by
    rw [sum_fin_add_two]
    simp only [d, extendTemps_zero, extendTemps_last, zero_mul, ite_self, Finset.sum_const_zero,
      add_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_fin_add_two]
    simp only [d, extendTemps_zero, extendTemps_last, extendTemps_interior, mul_zero, ite_self,
      add_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hne : interiorNode b ≠ interiorNode a ↔ b ≠ a :=
      not_congr interiorNode_injective.eq_iff
    simp [hne]
  have hvq : vecQuad (groundedLaplacian g) δ =
      (∑ a : Fin N, δ a ^ 2 * ∑ k : Fin (N + 2), if k ≠ interiorNode a then g (interiorNode a) k else 0) -
      (∑ a : Fin N, ∑ b : Fin N, if b ≠ a then δ a * g (interiorNode a) (interiorNode b) * δ b else 0) := by
    unfold vecQuad groundedLaplacian
    simp only [Matrix.of_apply]
    have hrow : ∀ a : Fin N,
        (∑ b : Fin N, δ a * (if a = b then ∑ k : Fin (N + 2),
          if k ≠ interiorNode a then g (interiorNode a) k else 0
          else -g (interiorNode a) (interiorNode b)) * δ b) =
        δ a ^ 2 * (∑ k : Fin (N + 2), if k ≠ interiorNode a then g (interiorNode a) k else 0) -
        ∑ b : Fin N, if b ≠ a then δ a * g (interiorNode a) (interiorNode b) * δ b else 0 := by
      intro a
      have hterm : ∀ b : Fin N,
          δ a * (if a = b then ∑ k : Fin (N + 2),
            if k ≠ interiorNode a then g (interiorNode a) k else 0
            else -g (interiorNode a) (interiorNode b)) * δ b =
          (if b = a then δ a ^ 2 * ∑ k : Fin (N + 2),
            if k ≠ interiorNode a then g (interiorNode a) k else 0 else 0) -
          (if b ≠ a then δ a * g (interiorNode a) (interiorNode b) * δ b else 0) := by
        intro b
        by_cases h : b = a
        · subst h; simp; ring
        · have h' : a ≠ b := Ne.symm h
          simp [h, h']
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq']
    simp_rw [hrow, Finset.sum_sub_distrib]
  linarith

private lemma mliEnergy_expand_around_min {N : ℕ}
    (g : Fin (N + 2) → Fin (N + 2) → ℝ) (hg : ∀ i j, g i j = g j i)
    (hg_nn : ∀ i j, 0 ≤ g i j)
    (θstar : Fin N → ℝ)
    (hmin : ∀ v : Fin N → ℝ, mliEnergy g (extendTemps 1 0 θstar) ≤ mliEnergy g (extendTemps 1 0 v))
    (v : Fin N → ℝ) :
    mliEnergy g (extendTemps 1 0 v) =
      mliEnergy g (extendTemps 1 0 θstar) + vecQuad (groundedLaplacian g) (v - θstar) := by
  set δ := v - θstar
  have hv_eq : v = θstar + δ := by ext i; simp [δ]
  let L : ℝ := ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
    if i < j then g i j * (extendTemps 1 0 θstar i - extendTemps 1 0 θstar j) *
      (extendTemps 0 0 δ i - extendTemps 0 0 δ j) else 0
  have hexpand : ∀ t : ℝ,
      mliEnergy g (extendTemps 1 0 (θstar + t • δ)) =
        mliEnergy g (extendTemps 1 0 θstar) + 2 * t * L +
        t ^ 2 * mliEnergy g (extendTemps 0 0 δ) := by
    intro t
    unfold mliEnergy
    have hpt : ∀ i j : Fin (N + 2),
        (if i < j then g i j * (extendTemps 1 0 (θstar + t • δ) i -
          extendTemps 1 0 (θstar + t • δ) j) ^ 2 else 0) =
        (if i < j then g i j * (extendTemps 1 0 θstar i - extendTemps 1 0 θstar j) ^ 2 else 0) +
        2 * t * (if i < j then g i j * (extendTemps 1 0 θstar i - extendTemps 1 0 θstar j) *
          (extendTemps 0 0 δ i - extendTemps 0 0 δ j) else 0) +
        t ^ 2 * (if i < j then g i j * (extendTemps 0 0 δ i - extendTemps 0 0 δ j) ^ 2 else 0) := by
      intro i j
      rw [extendTemps_add, extendTemps_add, extendTemps_smul_zero, extendTemps_smul_zero]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ = _ + 2 * t * L + _
    ring
  have hL0 : L = 0 := by
    by_contra hne
    let Q := mliEnergy g (extendTemps 0 0 δ)
    have hQ_nn : 0 ≤ Q := by
      unfold Q mliEnergy
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact mul_nonneg (hg_nn i j) (sq_nonneg _)
        · exact le_rfl
    have hquad_nn : ∀ t : ℝ, 0 ≤ 2 * t * L + t ^ 2 * Q := fun t => by
      have h1 := hmin (θstar + t • δ)
      have h2 := hexpand t
      linarith
    rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
    · have h1 := hquad_nn (-L)
      rw [← hQ0] at h1
      have hsq : 0 < L ^ 2 := sq_pos_of_ne_zero hne
      nlinarith
    · have h1 := hquad_nn (-L / Q)
      have hQne : Q ≠ 0 := ne_of_gt hQ_pos
      have hid : 2 * (-L / Q) * L + (-L / Q) ^ 2 * Q = -(L ^ 2 / Q) := by
        field_simp [hQne]; ring
      rw [hid] at h1
      have hpos : 0 < L ^ 2 / Q := div_pos (sq_pos_of_ne_zero hne) hQ_pos
      linarith
  rw [hv_eq]
  have h1 := hexpand 1
  simp only [one_smul, hL0, mul_zero, add_zero, one_pow, one_mul] at h1
  rw [h1, mliEnergy_zero_bc_eq_vecQuad g hg δ]

private lemma vecQuad_eq_dot_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    vecQuad M v = v ⬝ᵥ M.mulVec v := by
  simp only [vecQuad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma vecQuad_add_matrix {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    vecQuad (A + B) v = vecQuad A v + vecQuad B v := by
  rw [vecQuad_eq_dot_mulVec, vecQuad_eq_dot_mulVec, vecQuad_eq_dot_mulVec,
      Matrix.add_mulVec, dotProduct_add]

private lemma groundedLaplacian_isSymm {N : ℕ}
    (g : Fin (N + 2) → Fin (N + 2) → ℝ) (hg : ∀ i j, g i j = g j i) :
    (groundedLaplacian g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, groundedLaplacian, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', hg]

/-- **Theorem 4(a) (`thm:mli`, eq. `eq:mli_schur`): Linearized MLI Anderson–Duffin identity.**
For an `N`-shield network with symmetric nonnegative conductive and radiative conductances
`g_c, g_r` whose grounded interior Laplacian blocks `L_c, L_r` are positive definite:
1. `L_c + L_r` and the Anderson–Duffin parallel sum `L_c : L_r = L_c (L_c + L_r)⁻¹ L_r` are
   positive definite, and `L_c : L_r = (L_c⁻¹ + L_r⁻¹)⁻¹`.
2. Letting `θ_c^*` and `θ_r^*` be the decoupled minimizers achieving `G_spacer` and `G_{MLI,vac}`,
   and `θ^*` the coupled minimizer achieving `G_{MLI,coupled}`,
   `G_{MLI,coupled} = G_spacer + G_{MLI,vac} + (θ_c^* - θ_r^*)ᵀ (L_c : L_r) (θ_c^* - θ_r^*) ≥ G_spacer + G_{MLI,vac}`,
   with equality iff `θ_c^* = θ_r^*`. -/
theorem thm4a_mli_anderson_duffin {N : ℕ}
    (gc gr : Fin (N + 2) → Fin (N + 2) → ℝ)
    (hgc_symm : ∀ i j, gc i j = gc j i) (hgr_symm : ∀ i j, gr i j = gr j i)
    (hgc_nonneg : ∀ i j, 0 ≤ gc i j) (hgr_nonneg : ∀ i j, 0 ≤ gr i j)
    (hLc : (groundedLaplacian gc).PosDef) (hLr : (groundedLaplacian gr).PosDef)
    (θc θr θstar : Fin N → ℝ)
    (hθc : ∀ v : Fin N → ℝ, mliEnergy gc (extendTemps 1 0 θc) ≤ mliEnergy gc (extendTemps 1 0 v))
    (hθr : ∀ v : Fin N → ℝ, mliEnergy gr (extendTemps 1 0 θr) ≤ mliEnergy gr (extendTemps 1 0 v))
    (hθstar : ∀ v : Fin N → ℝ,
      mliEnergy gc (extendTemps 1 0 θstar) + mliEnergy gr (extendTemps 1 0 θstar) ≤
      mliEnergy gc (extendTemps 1 0 v) + mliEnergy gr (extendTemps 1 0 v)) :
    let Lc := groundedLaplacian gc
    let Lr := groundedLaplacian gr
    let Psum := parallelSum Lc Lr
    let Gspacer := mliEnergy gc (extendTemps 1 0 θc)
    let Gvac := mliEnergy gr (extendTemps 1 0 θr)
    let Gcoup := mliEnergy gc (extendTemps 1 0 θstar) + mliEnergy gr (extendTemps 1 0 θstar)
    Psum.PosDef ∧
    Psum = (Lc⁻¹ + Lr⁻¹)⁻¹ ∧
    Gcoup = Gspacer + Gvac + vecQuad Psum (fun i => θc i - θr i) ∧
    Gspacer + Gvac ≤ Gcoup ∧
    (Gcoup = Gspacer + Gvac ↔ θc = θr) := by
  dsimp only
  set Lc := groundedLaplacian gc
  set Lr := groundedLaplacian gr
  set Psum := parallelSum Lc Lr
  set Gspacer := mliEnergy gc (extendTemps 1 0 θc)
  set Gvac := mliEnergy gr (extendTemps 1 0 θr)
  set Gcoup := mliEnergy gc (extendTemps 1 0 θstar) + mliEnergy gr (extendTemps 1 0 θstar)
  have hLsum : (Lc + Lr).PosDef := hLc.add hLr
  have hLc_unit : IsUnit Lc.det := isUnit_iff_ne_zero.mpr (ne_of_gt hLc.det_pos)
  have hLr_unit : IsUnit Lr.det := isUnit_iff_ne_zero.mpr (ne_of_gt hLr.det_pos)
  have hLsum_unit : IsUnit (Lc + Lr).det := isUnit_iff_ne_zero.mpr (ne_of_gt hLsum.det_pos)
  have hLc_inv_mul : Lc⁻¹ * Lc = 1 := Matrix.nonsing_inv_mul Lc hLc_unit
  have hLr_inv_mul : Lr⁻¹ * Lr = 1 := Matrix.nonsing_inv_mul Lr hLr_unit
  have hLsum_mul_inv : (Lc + Lr) * (Lc + Lr)⁻¹ = 1 := Matrix.mul_nonsing_inv (Lc + Lr) hLsum_unit
  have hLsum_inv_mul : (Lc + Lr)⁻¹ * (Lc + Lr) = 1 := Matrix.nonsing_inv_mul (Lc + Lr) hLsum_unit
  have hPsum_eq : Psum = (Lc⁻¹ + Lr⁻¹)⁻¹ := by
    have hprod : (Lc⁻¹ + Lr⁻¹) * Psum = 1 := by
      dsimp only [Psum, parallelSum]
      calc (Lc⁻¹ + Lr⁻¹) * (Lc * (Lc + Lr)⁻¹ * Lr)
          = (Lc⁻¹ * Lc + Lr⁻¹ * Lc) * (Lc + Lr)⁻¹ * Lr := by
              simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = (Lr⁻¹ * Lr + Lr⁻¹ * Lc) * (Lc + Lr)⁻¹ * Lr := by
              rw [hLc_inv_mul, ← hLr_inv_mul]
        _ = Lr⁻¹ * ((Lc + Lr) * (Lc + Lr)⁻¹) * Lr := by
              rw [← Matrix.mul_add, add_comm Lr Lc]
              simp only [Matrix.mul_assoc]
        _ = Lr⁻¹ * 1 * Lr := by rw [hLsum_mul_inv]
        _ = 1 := by rw [Matrix.mul_one, hLr_inv_mul]
    exact (Matrix.inv_eq_right_inv hprod).symm
  have hPsum_posDef : Psum.PosDef := by
    rw [hPsum_eq]
    exact (hLc.inv.add hLr.inv).inv
  -- Complete the square for the coupled energy
  have hE_eq : ∀ v : Fin N → ℝ,
      mliEnergy gc (extendTemps 1 0 v) + mliEnergy gr (extendTemps 1 0 v) =
        Gspacer + Gvac + (vecQuad Lc (v - θc) + vecQuad Lr (v - θr)) := fun v => by
    rw [mliEnergy_expand_around_min gc hgc_symm hgc_nonneg θc hθc v,
        mliEnergy_expand_around_min gr hgr_symm hgr_nonneg θr hθr v]
    ring
  let d : Fin N → ℝ := θc - θr
  let v0 : Fin N → ℝ := θc - (Lc + Lr)⁻¹.mulVec (Lr.mulVec d)
  have hv0_c : v0 - θc = -((Lc + Lr)⁻¹.mulVec (Lr.mulVec d)) := by
    ext i; simp [v0]
  have hv0_r : v0 - θr = (Lc + Lr)⁻¹.mulVec (Lc.mulVec d) := by
    have h1 : d = (Lc + Lr)⁻¹.mulVec ((Lc + Lr).mulVec d) := by
      rw [Matrix.mulVec_mulVec, hLsum_inv_mul, Matrix.one_mulVec]
    have h2 : d = (Lc + Lr)⁻¹.mulVec (Lc.mulVec d) + (Lc + Lr)⁻¹.mulVec (Lr.mulVec d) := by
      conv_lhs => rw [h1]
      rw [Matrix.add_mulVec, Matrix.mulVec_add]
    have h3 : v0 - θr = d - (Lc + Lr)⁻¹.mulVec (Lr.mulVec d) := by
      ext i; simp [v0, d]; ring
    calc v0 - θr = d - (Lc + Lr)⁻¹.mulVec (Lr.mulVec d) := h3
      _ = ((Lc + Lr)⁻¹.mulVec (Lc.mulVec d) + (Lc + Lr)⁻¹.mulVec (Lr.mulVec d)) -
            (Lc + Lr)⁻¹.mulVec (Lr.mulVec d) := by rw [← h2]
      _ = (Lc + Lr)⁻¹.mulVec (Lc.mulVec d) := add_sub_cancel_right _ _
  have hstat : Lc.mulVec (v0 - θc) + Lr.mulVec (v0 - θr) = 0 := by
    have hLc_c : Lc.mulVec (v0 - θc) = -((Lc * (Lc + Lr)⁻¹ * Lr).mulVec d) := by
      rw [hv0_c, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hLr_r : Lr.mulVec (v0 - θr) = (Lr * (Lc + Lr)⁻¹ * Lc).mulVec d := by
      rw [hv0_r, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hcomm : Lc * (Lc + Lr)⁻¹ * Lr = Lr * (Lc + Lr)⁻¹ * Lc := by
      have h1 : Lc * (Lc + Lr)⁻¹ * Lr = (Lc⁻¹ + Lr⁻¹)⁻¹ := hPsum_eq
      have h2 : (Lr⁻¹ + Lc⁻¹) * (Lr * (Lc + Lr)⁻¹ * Lc) = 1 := by
        calc (Lr⁻¹ + Lc⁻¹) * (Lr * (Lc + Lr)⁻¹ * Lc)
            = (Lr⁻¹ * Lr + Lc⁻¹ * Lr) * (Lc + Lr)⁻¹ * Lc := by
                simp only [Matrix.add_mul, Matrix.mul_assoc]
          _ = (Lc⁻¹ * Lc + Lc⁻¹ * Lr) * (Lc + Lr)⁻¹ * Lc := by
                rw [hLr_inv_mul, ← hLc_inv_mul]
          _ = Lc⁻¹ * ((Lc + Lr) * (Lc + Lr)⁻¹) * Lc := by
                rw [← Matrix.mul_add]
                simp only [Matrix.mul_assoc]
          _ = Lc⁻¹ * 1 * Lc := by rw [hLsum_mul_inv]
          _ = 1 := by rw [Matrix.mul_one, hLc_inv_mul]
      have h3 : Lr * (Lc + Lr)⁻¹ * Lc = (Lr⁻¹ + Lc⁻¹)⁻¹ := (Matrix.inv_eq_right_inv h2).symm
      rw [h1, h3, add_comm]
    rw [hLc_c, hLr_r, hcomm, neg_add_cancel]
  have hv0_val : vecQuad Lc (v0 - θc) + vecQuad Lr (v0 - θr) = vecQuad Psum d := by
    rw [vecQuad_eq_dot_mulVec, vecQuad_eq_dot_mulVec, vecQuad_eq_dot_mulVec]
    have hneg : Lc.mulVec (v0 - θc) = -(Lr.mulVec (v0 - θr)) := eq_neg_of_add_eq_zero_left hstat
    have hdiff : (v0 - θr) - (v0 - θc) = d := by ext i; simp [d]
    have hLr_eq : Lr.mulVec (v0 - θr) = Psum.mulVec d := by
      have h1 : Lc.mulVec (v0 - θc) = -(Psum.mulVec d) := by
        rw [hv0_c, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Psum, parallelSum, Matrix.mul_assoc]
      have h2 := hstat
      rw [h1] at h2
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h2)
    calc (v0 - θc) ⬝ᵥ Lc.mulVec (v0 - θc) + (v0 - θr) ⬝ᵥ Lr.mulVec (v0 - θr)
        = (v0 - θc) ⬝ᵥ (-(Lr.mulVec (v0 - θr))) + (v0 - θr) ⬝ᵥ Lr.mulVec (v0 - θr) := by rw [hneg]
      _ = -((v0 - θc) ⬝ᵥ Lr.mulVec (v0 - θr)) + (v0 - θr) ⬝ᵥ Lr.mulVec (v0 - θr) := by
            rw [dotProduct_neg]
      _ = (v0 - θr) ⬝ᵥ Lr.mulVec (v0 - θr) - (v0 - θc) ⬝ᵥ Lr.mulVec (v0 - θr) := by ring
      _ = ((v0 - θr) - (v0 - θc)) ⬝ᵥ Lr.mulVec (v0 - θr) := (sub_dotProduct _ _ _).symm
      _ = d ⬝ᵥ Psum.mulVec d := by rw [hdiff, hLr_eq]
  have hcomplete : ∀ v : Fin N → ℝ,
      vecQuad Lc (v - θc) + vecQuad Lr (v - θr) =
        vecQuad Psum d + vecQuad (Lc + Lr) (v - v0) := fun v => by
    set δ := v - v0
    have hvc : v - θc = (v0 - θc) + δ := by ext i; simp [δ]
    have hvr : v - θr = (v0 - θr) + δ := by ext i; simp [δ]
    have hq_add : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsSymm) (a b : Fin N → ℝ),
        vecQuad M (a + b) = vecQuad M a + 2 * (b ⬝ᵥ M.mulVec a) + vecQuad M b := by
      intro M hM a b
      rw [vecQuad_eq_dot_mulVec, vecQuad_eq_dot_mulVec, vecQuad_eq_dot_mulVec,
          Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have hsym : a ⬝ᵥ M.mulVec b = b ⬝ᵥ M.mulVec a := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
      linarith
    rw [hvc, hvr,
        hq_add Lc (groundedLaplacian_isSymm gc hgc_symm),
        hq_add Lr (groundedLaplacian_isSymm gr hgr_symm),
        vecQuad_add_matrix]
    have hcross : δ ⬝ᵥ Lc.mulVec (v0 - θc) + δ ⬝ᵥ Lr.mulVec (v0 - θr) = 0 := by
      rw [← dotProduct_add, hstat, dotProduct_zero]
    linarith [hv0_val]
  have hGcoup_eq : Gcoup = Gspacer + Gvac + vecQuad Psum d := by
    have hle1 : Gcoup ≤ Gspacer + Gvac + vecQuad Psum d := by
      have h1 := hθstar v0
      rw [hE_eq v0, hcomplete v0] at h1
      have h0 : vecQuad (Lc + Lr) (v0 - v0) = 0 := by simp [vecQuad]
      linarith
    have hle2 : Gspacer + Gvac + vecQuad Psum d ≤ Gcoup := by
      have h1 := hE_eq θstar
      rw [hcomplete θstar] at h1
      have hnn : 0 ≤ vecQuad (Lc + Lr) (θstar - v0) := by
        rw [vecQuad_eq_dot_mulVec]
        exact posDef_dotProduct_mulVec_nonneg hLsum (θstar - v0)
      linarith
    linarith
  have hd_eq : (fun i => θc i - θr i) = d := rfl
  have hPsum_nn : 0 ≤ vecQuad Psum d := by
    rw [vecQuad_eq_dot_mulVec]
    exact posDef_dotProduct_mulVec_nonneg hPsum_posDef d
  refine ⟨hPsum_posDef, hPsum_eq, by rw [hd_eq]; exact hGcoup_eq, by linarith, ?_⟩
  rw [hGcoup_eq]
  constructor
  · intro heq
    have hq0 : vecQuad Psum d = 0 := by linarith
    have hd0 : d = 0 := by
      by_contra hne
      have hpos : 0 < d ⬝ᵥ Psum.mulVec d := posDef_dotProduct_mulVec_pos hPsum_posDef hne
      rw [← vecQuad_eq_dot_mulVec] at hpos
      linarith
    exact sub_eq_zero.mp hd0
  · intro hcr
    have hd0 : d = 0 := sub_eq_zero.mpr hcr
    simp [hd0, vecQuad]

private lemma power_ineq_16_25 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (16 / 25 : ℝ) * (a ^ ((5 : ℝ) / 2) - b ^ ((5 : ℝ) / 2)) ^ 2 ≤ (a - b) * (a ^ 4 - b ^ 4) := by
  have hmain : ∀ u v : ℝ, 0 ≤ v → v ≤ u →
      (16 / 25 : ℝ) * (u ^ ((5 : ℝ) / 2) - v ^ ((5 : ℝ) / 2)) ^ 2 ≤ (u - v) * (u ^ 4 - v ^ 4) := by
    intro u v hv hvu
    rcases eq_or_lt_of_le (le_trans hv hvu) with rfl | hu
    · have hv0 : v = 0 := le_antisymm hvu hv
      subst hv0; simp
    · let x := Real.sqrt (v / u)
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      have hxsq : x ^ 2 = v / u := Real.sq_sqrt (div_nonneg hv (le_of_lt hu))
      have hv_eq : v = u * x ^ 2 := by
        rw [hxsq]; field_simp [ne_of_gt hu]
      have hv52 : v ^ ((5 : ℝ) / 2) = u ^ ((5 : ℝ) / 2) * x ^ 5 := by
        rw [hv_eq, Real.mul_rpow (le_of_lt hu) (sq_nonneg x)]
        congr 1
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0]
        norm_num
      have hu52_sq : (u ^ ((5 : ℝ) / 2)) ^ 2 = u ^ 5 := by
        rw [← Real.rpow_natCast (u ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hu)]
        norm_num
      have hfac : 25 * (1 - x ^ 2) * (1 - x ^ 8) - 16 * (1 - x ^ 5) ^ 2 =
          (x - 1) ^ 4 * (3 * x ^ 2 + 4 * x + 3) * (3 * x ^ 4 + 8 * x ^ 3 + 8 * x ^ 2 + 8 * x + 3) := by
        ring
      have hpoly_nn : 0 ≤ 25 * (1 - x ^ 2) * (1 - x ^ 8) - 16 * (1 - x ^ 5) ^ 2 := by
        rw [hfac]
        have h1 : 0 ≤ (x - 1) ^ 4 := by positivity
        have h2 : 0 ≤ 3 * x ^ 2 + 4 * x + 3 := by nlinarith
        have h3 : 0 ≤ 3 * x ^ 4 + 8 * x ^ 3 + 8 * x ^ 2 + 8 * x + 3 := by positivity
        exact mul_nonneg (mul_nonneg h1 h2) h3
      have hdiff : (u - v) * (u ^ 4 - v ^ 4) -
          (16 / 25 : ℝ) * (u ^ ((5 : ℝ) / 2) - v ^ ((5 : ℝ) / 2)) ^ 2 =
          (u ^ 5 / 25) * (25 * (1 - x ^ 2) * (1 - x ^ 8) - 16 * (1 - x ^ 5) ^ 2) := by
        rw [hv52]
        have hsq : (u ^ ((5 : ℝ) / 2) - u ^ ((5 : ℝ) / 2) * x ^ 5) ^ 2 =
            u ^ 5 * (1 - x ^ 5) ^ 2 := by
          calc (u ^ ((5 : ℝ) / 2) - u ^ ((5 : ℝ) / 2) * x ^ 5) ^ 2
              = (u ^ ((5 : ℝ) / 2)) ^ 2 * (1 - x ^ 5) ^ 2 := by ring
            _ = u ^ 5 * (1 - x ^ 5) ^ 2 := by rw [hu52_sq]
        rw [hsq, hv_eq]
        ring
      have hnn : 0 ≤ (u ^ 5 / 25) * (25 * (1 - x ^ 2) * (1 - x ^ 8) - 16 * (1 - x ^ 5) ^ 2) :=
        mul_nonneg (div_nonneg (pow_nonneg (le_of_lt hu) 5) (by norm_num)) hpoly_nn
      linarith
  rcases le_total b a with hba | hab
  · exact hmain a b hb hba
  · have h := hmain b a ha hab
    have h1 : (b ^ ((5 : ℝ) / 2) - a ^ ((5 : ℝ) / 2)) ^ 2 =
        (a ^ ((5 : ℝ) / 2) - b ^ ((5 : ℝ) / 2)) ^ 2 := by ring
    have h2 : (b - a) * (b ^ 4 - a ^ 4) = (a - b) * (a ^ 4 - b ^ 4) := by ring
    linarith

private lemma power_ratio_ge_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (b ^ 4 - a ^ 4) ≤ (b ^ ((5 : ℝ) / 2) - a ^ ((5 : ℝ) / 2)) ^ 2 := by
  rcases eq_or_lt_of_le (le_trans ha hab) with rfl | hb
  · have ha0 : a = 0 := le_antisymm hab ha
    subst ha0; simp
  · let x := Real.sqrt (a / b)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hxsq : x ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha (le_of_lt hb))
    have ha_eq : a = b * x ^ 2 := by
      rw [hxsq]; field_simp [ne_of_gt hb]
    have ha52 : a ^ ((5 : ℝ) / 2) = b ^ ((5 : ℝ) / 2) * x ^ 5 := by
      rw [ha_eq, Real.mul_rpow (le_of_lt hb) (sq_nonneg x)]
      congr 1
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0]
      norm_num
    have hb52_sq : (b ^ ((5 : ℝ) / 2)) ^ 2 = b ^ 5 := by
      rw [← Real.rpow_natCast (b ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hb)]
      norm_num
    have hid : (1 - x ^ 5) ^ 2 - (1 - x ^ 2) * (1 - x ^ 8) = x ^ 2 * (1 - x ^ 3) ^ 2 := by ring
    have hdiff : (b ^ ((5 : ℝ) / 2) - a ^ ((5 : ℝ) / 2)) ^ 2 - (b - a) * (b ^ 4 - a ^ 4) =
        b ^ 5 * (x ^ 2 * (1 - x ^ 3) ^ 2) := by
      rw [ha52]
      have hsq : (b ^ ((5 : ℝ) / 2) - b ^ ((5 : ℝ) / 2) * x ^ 5) ^ 2 =
          b ^ 5 * (1 - x ^ 5) ^ 2 := by
        calc (b ^ ((5 : ℝ) / 2) - b ^ ((5 : ℝ) / 2) * x ^ 5) ^ 2
            = (b ^ ((5 : ℝ) / 2)) ^ 2 * (1 - x ^ 5) ^ 2 := by ring
          _ = b ^ 5 * (1 - x ^ 5) ^ 2 := by rw [hb52_sq]
      rw [hsq, ha_eq]
      ring
    have hnn : 0 ≤ b ^ 5 * (x ^ 2 * (1 - x ^ 3) ^ 2) := by positivity
    linarith

private lemma mliCond_le {N : ℕ} (g : Fin (N + 2) → Fin (N + 2) → ℝ)
    (hg_nn : ∀ i j, 0 ≤ g i j) (v : Fin N → ℝ) :
    mliCond g ≤ mliEnergy g (extendTemps 1 0 v) := by
  refine csInf_le ⟨0, ?_⟩ ⟨v, rfl⟩
  rintro val ⟨w, rfl⟩
  unfold mliEnergy
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (hg_nn i j) (sq_nonneg _)
  · exact le_rfl

private lemma mliCond_chain {N : ℕ} (g : Fin (N + 2) → Fin (N + 2) → ℝ)
    (hg_symm : ∀ i j, g i j = g j i)
    (hnn : ∀ i j : Fin (N + 2), (i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) → g i j = 0)
    (hpos : ∀ j : Fin (N + 1),
      0 < g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) :
    mliCond g = (∑ j : Fin (N + 1),
      (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)⁻¹)⁻¹ := by
  let gEdge : Fin (N + 1) → ℝ := fun j =>
    g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
  have hgEdge_pos : ∀ j, 0 < gEdge j := hpos
  let Rtot : ℝ := ∑ j : Fin (N + 1), (gEdge j)⁻¹
  have hRtot_pos : 0 < Rtot :=
    Finset.sum_pos (fun j _ => inv_pos.mpr (hgEdge_pos j)) Finset.univ_nonempty
  have hchain_energy : ∀ θ : Fin (N + 2) → ℝ,
      mliEnergy g θ = ∑ j : Fin (N + 1),
        gEdge j * (θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
          θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) ^ 2 := by
    intro θ
    unfold mliEnergy
    have hsplit : ∀ i : Fin (N + 2),
        (∑ j : Fin (N + 2), if i < j then g i j * (θ i - θ j) ^ 2 else 0) =
        if h : i.val < N + 1 then
          g i ⟨i.val + 1, Nat.add_lt_add_right h 1⟩ *
            (θ i - θ ⟨i.val + 1, Nat.add_lt_add_right h 1⟩) ^ 2
        else 0 := by
      intro i
      split_ifs with hi
      · let j0 : Fin (N + 2) := ⟨i.val + 1, Nat.add_lt_add_right hi 1⟩
        rw [Finset.sum_eq_single j0]
        · have hlt : i < j0 := by show i.val < i.val + 1; omega
          simp [j0, hlt]
        · intro j _ hne
          by_cases hlt : i < j
          · have h1 : i.val + 1 ≠ j.val := fun heq => hne (Fin.ext heq.symm)
            have h2 : j.val + 1 ≠ i.val := by
              have : i.val < j.val := hlt; omega
            simp [hlt, hnn i j ⟨h1, h2⟩]
          · simp [hlt]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬i < j := by
          intro hlt; have : i.val < j.val := hlt; omega
        simp [hnot]
    simp_rw [hsplit]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, gEdge]
    rfl
  have hge : Rtot⁻¹ ≤ mliCond g := by
    refine le_csInf ⟨_, fun _ => 0, rfl⟩ ?_
    rintro val ⟨v, rfl⟩
    rw [hchain_energy]
    let θ := extendTemps 1 0 v
    have htele : (∑ j : Fin (N + 1),
        (θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
          θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)) = 1 := by
      rw [fin_sum_telescope θ]
      simp only [θ, extendTemps_zero, extendTemps_last]
      ring
    have hcs : (∑ j : Fin (N + 1),
        (θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
          θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)) ^ 2 ≤
        Rtot * (∑ j : Fin (N + 1),
          gEdge j * (θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
            θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin (N + 1) => (gEdge j) ^ (-(1 / 2 : ℝ)))
        (fun j : Fin (N + 1) =>
          (gEdge j) ^ ((1 / 2 : ℝ)) * (θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
            θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩))
      have hL_eq : ∀ j : Fin (N + 1),
          (gEdge j) ^ (-(1 / 2 : ℝ)) * ((gEdge j) ^ ((1 / 2 : ℝ)) *
            (θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
              θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)) =
          θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
            θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ := fun j => by
        rw [← mul_assoc, ← Real.rpow_add (hgEdge_pos j)]
        norm_num
      have hR1 : ∀ j : Fin (N + 1), ((gEdge j) ^ (-(1 / 2 : ℝ))) ^ 2 = (gEdge j)⁻¹ := fun j => by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt (hgEdge_pos j))]
        norm_num
        exact Real.rpow_neg_one _
      have hR2 : ∀ j : Fin (N + 1),
          ((gEdge j) ^ ((1 / 2 : ℝ)) * (θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
            θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)) ^ 2 =
          gEdge j * (θ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
            θ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) ^ 2 := fun j => by
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt (hgEdge_pos j))]
        norm_num
      simp_rw [hL_eq, hR1, hR2] at h1
      exact h1
    rw [htele, one_pow] at hcs
    rw [inv_le_iff_one_le_mul₀ hRtot_pos]
    simpa [mul_comm] using hcs
  have hle : mliCond g ≤ Rtot⁻¹ := by
    let θopt : Fin (N + 2) → ℝ := fun k =>
      1 - (1 / Rtot) * ∑ j : Fin (N + 1), if j.val < k.val then (gEdge j)⁻¹ else 0
    let vopt : Fin N → ℝ := fun a => θopt (interiorNode a)
    have hext : extendTemps 1 0 vopt = θopt := by
      ext k
      unfold extendTemps vopt
      split_ifs with h0 hN
      · have hk : k = 0 := Fin.ext h0
        subst hk; simp [θopt]
      · have hk : k = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := Fin.ext hN
        subst hk
        simp only [θopt]
        have hall : (∑ j : Fin (N + 1), if j.val < N + 1 then (gEdge j)⁻¹ else 0) = Rtot := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [j.isLt]
        rw [hall, one_div_mul_cancel (ne_of_gt hRtot_pos), sub_self]
      · congr 1; ext; simp [interiorNode]; omega
    have hnn_g : ∀ i j, 0 ≤ g i j := by
      intro i j
      by_cases h1 : i.val + 1 = j.val
      · let j0 : Fin (N + 1) := ⟨i.val, by omega⟩
        have hpos' := hpos j0
        have hi_eq : (⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩ : Fin (N + 2)) = i := Fin.ext rfl
        have hj_eq : (⟨j0.val + 1, Nat.add_lt_add_right j0.isLt 1⟩ : Fin (N + 2)) = j := Fin.ext h1
        rw [hi_eq, hj_eq] at hpos'
        exact le_of_lt hpos'
      · by_cases h2 : j.val + 1 = i.val
        · rw [hg_symm i j]
          let j0 : Fin (N + 1) := ⟨j.val, by omega⟩
          have hpos' := hpos j0
          have hj_eq : (⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩ : Fin (N + 2)) = j := Fin.ext rfl
          have hi_eq : (⟨j0.val + 1, Nat.add_lt_add_right j0.isLt 1⟩ : Fin (N + 2)) = i := Fin.ext h2
          rw [hj_eq, hi_eq] at hpos'
          exact le_of_lt hpos'
        · rw [hnn i j ⟨h1, h2⟩]
    have hle1 : mliCond g ≤ mliEnergy g (extendTemps 1 0 vopt) := mliCond_le g hnn_g vopt
    rw [hext, hchain_energy] at hle1
    have hstep : ∀ j : Fin (N + 1),
        θopt ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
          θopt ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ = (gEdge j)⁻¹ / Rtot := fun j => by
      dsimp only [θopt]
      have hdiff_sum :
          (∑ k : Fin (N + 1), if k.val < j.val + 1 then (gEdge k)⁻¹ else 0) -
          (∑ k : Fin (N + 1), if k.val < j.val then (gEdge k)⁻¹ else 0) = (gEdge j)⁻¹ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp
        · intro k _ hne
          have hne' : k.val ≠ j.val := fun h => hne (Fin.ext h)
          have hiff : k.val < j.val + 1 ↔ k.val < j.val := by omega
          simp [hiff]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hR0 : Rtot ≠ 0 := ne_of_gt hRtot_pos
      calc 1 - (1 / Rtot) * (∑ k : Fin (N + 1), if k.val < j.val then (gEdge k)⁻¹ else 0) -
            (1 - (1 / Rtot) * (∑ k : Fin (N + 1), if k.val < j.val + 1 then (gEdge k)⁻¹ else 0))
          = (1 / Rtot) * ((∑ k : Fin (N + 1), if k.val < j.val + 1 then (gEdge k)⁻¹ else 0) -
              (∑ k : Fin (N + 1), if k.val < j.val then (gEdge k)⁻¹ else 0)) := by ring
        _ = (1 / Rtot) * (gEdge j)⁻¹ := by rw [hdiff_sum]
        _ = (gEdge j)⁻¹ / Rtot := by ring
    simp_rw [hstep] at hle1
    have hval : (∑ j : Fin (N + 1), gEdge j * ((gEdge j)⁻¹ / Rtot) ^ 2) = Rtot⁻¹ := by
      have hpt : ∀ j : Fin (N + 1),
          gEdge j * ((gEdge j)⁻¹ / Rtot) ^ 2 = (gEdge j)⁻¹ / Rtot ^ 2 := fun j => by
        have hg0 : gEdge j ≠ 0 := ne_of_gt (hgEdge_pos j)
        field_simp [hg0]
      simp_rw [hpt, ← Finset.sum_div]
      change Rtot / Rtot ^ 2 = Rtot⁻¹
      have hR0 : Rtot ≠ 0 := ne_of_gt hRtot_pos
      field_simp [hR0]
    linarith
  exact le_antisymm hle hge

/-- **Theorem 4(b) (`thm:mli`, eqs. `eq:mli_nl`, `eq:poly_fact`):
Nonlinear `T⁴` discrete MLI bound and proportional-chain telescoping dichotomy.**
1. Exact 4th-order factorization `eq:poly_fact` and power inequality
   `(a - b)(a⁴ - b⁴) ≥ (16/25)(a^{5/2} - b^{5/2})²` for all `a, b ≥ 0`.
2. For any nonlinear `T⁴` MLI network solution `T` with `g_c, g_r ≥ 0` symmetric,
   `(L_c + L_r).PosDef`, and `T_H > T_C ≥ 0`:
   - discrete maximum principle `T_C ≤ T_j ≤ T_H` for all `j`;
   - `Q_{MLI,NL} ≥ (16/25) ((T_H^{5/2} - T_C^{5/2})² / (T_H⁴ - T_C⁴)) G_spacer + Q_{MLI,vac}^{NL} ≥ (16/25) Q_spacer + Q_{MLI,vac}^{NL}`.
3. For any nearest-neighbor chain with strictly positive radiative conductances `g_{r,j,j+1} > 0`
   and proportional conductive edges `g_{c,j,j+1} = c · g_{r,j,j+1}` (`c ≥ 0`), the coupled heat
   flow telescopes identically to `Q_{MLI,NL} = Q_spacer + Q_{MLI,vac}^{NL}` (zero excess). -/
theorem thm4b_mli_nonlinear_and_telescoping {N : ℕ}
    (gc gr : Fin (N + 2) → Fin (N + 2) → ℝ)
    (hgc_symm : ∀ i j, gc i j = gc j i) (hgr_symm : ∀ i j, gr i j = gr j i)
    (hgc_nonneg : ∀ i j, 0 ≤ gc i j) (hgr_nonneg : ∀ i j, 0 ≤ gr i j)
    (hLsum : (groundedLaplacian gc + groundedLaplacian gr).PosDef)
    {TH TC Q : ℝ} (hTC : 0 ≤ TC) (hTC_lt : TC < TH)
    (T : Fin (N + 2) → ℝ) (hsol : IsNonlinearMLISolution gc gr TH TC Q T) :
    -- (1) Exact 4th-order factorization and (a-b)(a⁴-b⁴) ≥ (16/25)(a^{5/2}-b^{5/2})²
    (∀ x : ℝ, 25 * (1 - x ^ 2) * (1 - x ^ 8) - 16 * (1 - x ^ 5) ^ 2 =
      (x - 1) ^ 4 * (3 * x ^ 2 + 4 * x + 3) * (3 * x ^ 4 + 8 * x ^ 3 + 8 * x ^ 2 + 8 * x + 3)) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (16 / 25 : ℝ) * (a ^ ((5 : ℝ) / 2) - b ^ ((5 : ℝ) / 2)) ^ 2 ≤ (a - b) * (a ^ 4 - b ^ 4)) ∧
    -- (2) Discrete maximum principle T_C ≤ T_j ≤ T_H
    (∀ j : Fin (N + 2), TC ≤ T j ∧ T j ≤ TH) ∧
    -- (3) Nonlinear 16/25 MLI bound eq:mli_nl and its (16/25) Q_spacer + Q_vac corollary
    (let Gspacer := mliCond gc
     let Qspacer := Gspacer * (TH - TC)
     let QvacNL := mliCond gr * (TH ^ 4 - TC ^ 4)
     (16 / 25 : ℝ) * ((TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 / (TH ^ 4 - TC ^ 4)) * Gspacer +
       QvacNL ≤ Q ∧
     (16 / 25 : ℝ) * Qspacer + QvacNL ≤ Q) ∧
    -- (4) Proportional nearest-neighbor chain zero-excess telescoping dichotomy
    (∀ c : ℝ, 0 ≤ c →
      (∀ i j : Fin (N + 2), (i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) → gc i j = 0 ∧ gr i j = 0) →
      (∀ j : Fin (N + 1), 0 < gr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) →
      (∀ i j : Fin (N + 2), gc i j = c * gr i j) →
      Q = mliCond gc * (TH - TC) + mliCond gr * (TH ^ 4 - TC ^ 4)) := by
  rcases hsol with ⟨hT0, hTL, hT_nn, hflux0, hflux_int⟩
  have hTH_pos : 0 < TH := lt_of_le_of_lt hTC hTC_lt
  have hpow4_strict : ∀ {x y : ℝ}, 0 ≤ x → x < y → x ^ 4 < y ^ 4 := fun hx hxy =>
    pow_lt_pow_left₀ hxy hx (by norm_num)
  have hpow4_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → x ^ 4 ≤ y ^ 4 := fun hx hxy =>
    pow_le_pow_left₀ hx hxy 4
  have hmax_princ : ∀ j : Fin (N + 2), TC ≤ T j ∧ T j ≤ TH := by
    have hupper : ∀ j : Fin (N + 2), T j ≤ TH := by
      by_contra hnot
      push_neg at hnot
      obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ T Finset.univ_nonempty
      obtain ⟨j1, hj1⟩ := hnot
      have hM_gt : TH < T jmax := lt_of_lt_of_le hj1 (hjmax j1 (Finset.mem_univ _))
      let v : Fin N → ℝ := fun a => if T (interiorNode a) = T jmax then 1 else 0
      have hv_ne : v ≠ 0 := by
        have hj0 : jmax ≠ 0 := fun h => by rw [h, hT0] at hM_gt; exact lt_irrefl _ hM_gt
        have hjL : jmax ≠ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := fun h => by
          rw [h, hTL] at hM_gt; linarith
        have hj_val0 : jmax.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hj_valL : jmax.val ≠ N + 1 := fun h => hjL (Fin.ext h)
        let a0 : Fin N := ⟨jmax.val - 1, by omega⟩
        have ha0 : interiorNode a0 = jmax := by ext; simp [interiorNode, a0]; omega
        intro hv0
        have h1 : v a0 = 0 := congrFun hv0 a0
        simp [v, ha0] at h1
      have hquad_pos : 0 < vecQuad (groundedLaplacian gc + groundedLaplacian gr) v := by
        rw [vecQuad_eq_dot_mulVec]
        exact posDef_dotProduct_mulVec_pos hLsum hv_ne
      rw [vecQuad_add_matrix,
          ← mliEnergy_zero_bc_eq_vecQuad gc hgc_symm v,
          ← mliEnergy_zero_bc_eq_vecQuad gr hgr_symm v] at hquad_pos
      have hsum_pos : 0 < ∑ a : Fin N, v a * ∑ i : Fin (N + 2),
          (gc (interiorNode a) i * (T (interiorNode a) - T i) +
           gr (interiorNode a) i * (T (interiorNode a) ^ 4 - T i ^ 4)) := by
        have h2 : 0 < ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
            (gc i j + gr i j) * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2 := by
          have hc2 := symm_sum_lt_eq_half
            (fun i j => gc i j * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2)
            (fun i j => by rw [hgc_symm i j]; ring) (fun i => by ring)
          have hr2 := symm_sum_lt_eq_half
            (fun i j => gr i j * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2)
            (fun i j => by rw [hgr_symm i j]; ring) (fun i => by ring)
          have hsum_eq : (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
              (gc i j + gr i j) * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2) =
              2 * (mliEnergy gc (extendTemps 0 0 v) + mliEnergy gr (extendTemps 0 0 v)) := by
            unfold mliEnergy
            rw [mul_add, hc2, hr2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        -- There exists an edge (i, j) with (gc+gr) > 0 and extendTemps v i ≠ extendTemps v j
        have hex : ∃ i j : Fin (N + 2),
            0 < (gc i j + gr i j) * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2 := by
          by_contra hnone
          push_neg at hnone
          have hle0 : ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
              (gc i j + gr i j) * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2 ≤ 0 :=
            Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hnone i j
          linarith
        obtain ⟨i0, j0, hpos_edge⟩ := hex
        have hg_pos : 0 < gc i0 j0 + gr i0 j0 := by
          by_contra hle; push_neg at hle
          have hnn : 0 ≤ gc i0 j0 + gr i0 j0 := add_nonneg (hgc_nonneg i0 j0) (hgr_nonneg i0 j0)
          have h0 : gc i0 j0 + gr i0 j0 = 0 := le_antisymm hle hnn
          rw [h0, zero_mul] at hpos_edge; exact lt_irrefl _ hpos_edge
        have hdiff_ne : extendTemps 0 0 v i0 ≠ extendTemps 0 0 v j0 := by
          intro heq; rw [heq, sub_self, sq, mul_zero, mul_zero] at hpos_edge; exact lt_irrefl _ hpos_edge
        -- One of i0, j0 has extendTemps = 1 (hence interiorNode with T = T jmax) and the other = 0 (hence T < T jmax)
        have hval01 : ∀ k : Fin (N + 2),
            (extendTemps 0 0 v k = 1 ∧ ∃ a : Fin N, k = interiorNode a ∧ T k = T jmax) ∨
            (extendTemps 0 0 v k = 0 ∧ T k < T jmax) := by
          intro k
          by_cases hk0 : k = 0
          · right; subst hk0; exact ⟨extendTemps_zero 0 0 v, by rw [hT0]; exact hM_gt⟩
          · by_cases hkL : k = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
            · right; subst hkL; exact ⟨extendTemps_last 0 0 v, by rw [hTL]; linarith⟩
            · have hk_v0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
              have hk_vL : k.val ≠ N + 1 := fun h => hkL (Fin.ext h)
              let a : Fin N := ⟨k.val - 1, by omega⟩
              have ha : interiorNode a = k := by ext; simp [interiorNode, a]; omega
              rw [← ha, extendTemps_interior]
              dsimp only [v]
              by_cases hT : T (interiorNode a) = T jmax
              · left; refine ⟨by simp [hT], a, rfl, hT⟩
              · right; simp [hT]
                exact lt_of_le_of_ne (hjmax (interiorNode a) (Finset.mem_univ _)) hT
        have hex_int : ∃ (a : Fin N) (j : Fin (N + 2)),
            v a = 1 ∧ T (interiorNode a) = T jmax ∧ T j < T jmax ∧
            0 < gc (interiorNode a) j + gr (interiorNode a) j := by
          rcases hval01 i0 with ⟨hi1, a, rfl, hTi⟩ | ⟨hi0, hTi⟩
          · rcases hval01 j0 with ⟨hj1, _, _, _⟩ | ⟨_, hTj⟩
            · exact absurd (hi1.trans hj1.symm) hdiff_ne
            · refine ⟨a, j0, ?_, hTi, hTj, hg_pos⟩
              simp [v, hTi]
          · rcases hval01 j0 with ⟨_, a, rfl, hTj⟩ | ⟨hj0, _⟩
            · refine ⟨a, i0, ?_, hTj, hTi, ?_⟩
              · simp [v, hTj]
              · rw [hgc_symm, hgr_symm]; exact hg_pos
            · exact absurd (hi0.trans hj0.symm) hdiff_ne
        obtain ⟨a0, j1', hva0, hTa0, hTj1, hg_pos'⟩ := hex_int
        have hterm_nn : ∀ a : Fin N, 0 ≤ v a * ∑ i : Fin (N + 2),
            (gc (interiorNode a) i * (T (interiorNode a) - T i) +
             gr (interiorNode a) i * (T (interiorNode a) ^ 4 - T i ^ 4)) := fun a => by
          dsimp only [v]
          split_ifs with hT
          · rw [one_mul]
            refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
            · exact mul_nonneg (hgc_nonneg _ _) (by linarith [hjmax i (Finset.mem_univ _)])
            · exact mul_nonneg (hgr_nonneg _ _)
                (sub_nonneg.mpr (hpow4_mono (hT_nn i) (by linarith [hjmax i (Finset.mem_univ _)])))
          · simp
        have hterm_pos : 0 < v a0 * ∑ i : Fin (N + 2),
            (gc (interiorNode a0) i * (T (interiorNode a0) - T i) +
             gr (interiorNode a0) i * (T (interiorNode a0) ^ 4 - T i ^ 4)) := by
          rw [hva0, one_mul]
          refine Finset.sum_pos' (fun i _ => add_nonneg
            (mul_nonneg (hgc_nonneg _ _) (by linarith [hjmax i (Finset.mem_univ _)]))
            (mul_nonneg (hgr_nonneg _ _)
              (sub_nonneg.mpr (hpow4_mono (hT_nn i) (by linarith [hjmax i (Finset.mem_univ _)])))))
            ⟨j1', Finset.mem_univ _, ?_⟩
          have hd1 : 0 < T (interiorNode a0) - T j1' := by linarith
          have hd4 : 0 < T (interiorNode a0) ^ 4 - T j1' ^ 4 :=
            sub_pos.mpr (hpow4_strict (hT_nn j1') (by linarith))
          rcases eq_or_lt_of_le (hgc_nonneg (interiorNode a0) j1') with hc0 | hcpos
          · have hrpos : 0 < gr (interiorNode a0) j1' := by linarith
            rw [← hc0, zero_mul, zero_add]
            exact mul_pos hrpos hd4
          · exact add_pos_of_pos_of_nonneg (mul_pos hcpos hd1)
              (mul_nonneg (hgr_nonneg _ _) (le_of_lt hd4))
        exact Finset.sum_pos' (fun a _ => hterm_nn a) ⟨a0, Finset.mem_univ _, hterm_pos⟩
      have hsum_zero : (∑ a : Fin N, v a * ∑ i : Fin (N + 2),
          (gc (interiorNode a) i * (T (interiorNode a) - T i) +
           gr (interiorNode a) i * (T (interiorNode a) ^ 4 - T i ^ 4))) = 0 := by
        refine Finset.sum_eq_zero fun a _ => by rw [hflux_int a, mul_zero]
      linarith
    have hlower : ∀ j : Fin (N + 2), TC ≤ T j := by
      by_contra hnot
      push_neg at hnot
      obtain ⟨jmin, _, hjmin⟩ := Finset.exists_min_image Finset.univ T Finset.univ_nonempty
      obtain ⟨j1, hj1⟩ := hnot
      have hm_lt : T jmin < TC := lt_of_le_of_lt (hjmin j1 (Finset.mem_univ _)) hj1
      let v : Fin N → ℝ := fun a => if T (interiorNode a) = T jmin then 1 else 0
      have hv_ne : v ≠ 0 := by
        have hj0 : jmin ≠ 0 := fun h => by rw [h, hT0] at hm_lt; linarith
        have hjL : jmin ≠ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := fun h => by
          rw [h, hTL] at hm_lt; exact lt_irrefl _ hm_lt
        have hj_val0 : jmin.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hj_valL : jmin.val ≠ N + 1 := fun h => hjL (Fin.ext h)
        let a0 : Fin N := ⟨jmin.val - 1, by omega⟩
        have ha0 : interiorNode a0 = jmin := by ext; simp [interiorNode, a0]; omega
        intro hv0
        have h1 : v a0 = 0 := congrFun hv0 a0
        simp [v, ha0] at h1
      have hquad_pos : 0 < vecQuad (groundedLaplacian gc + groundedLaplacian gr) v := by
        rw [vecQuad_eq_dot_mulVec]
        exact posDef_dotProduct_mulVec_pos hLsum hv_ne
      rw [vecQuad_add_matrix,
          ← mliEnergy_zero_bc_eq_vecQuad gc hgc_symm v,
          ← mliEnergy_zero_bc_eq_vecQuad gr hgr_symm v] at hquad_pos
      have hsum_neg : (∑ a : Fin N, v a * ∑ i : Fin (N + 2),
          (gc (interiorNode a) i * (T (interiorNode a) - T i) +
           gr (interiorNode a) i * (T (interiorNode a) ^ 4 - T i ^ 4))) < 0 := by
        have h2 : 0 < ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
            (gc i j + gr i j) * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2 := by
          have hc2 := symm_sum_lt_eq_half
            (fun i j => gc i j * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2)
            (fun i j => by rw [hgc_symm i j]; ring) (fun i => by ring)
          have hr2 := symm_sum_lt_eq_half
            (fun i j => gr i j * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2)
            (fun i j => by rw [hgr_symm i j]; ring) (fun i => by ring)
          have hsum_eq : (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
              (gc i j + gr i j) * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2) =
              2 * (mliEnergy gc (extendTemps 0 0 v) + mliEnergy gr (extendTemps 0 0 v)) := by
            unfold mliEnergy
            rw [mul_add, hc2, hr2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        have hex : ∃ i j : Fin (N + 2),
            0 < (gc i j + gr i j) * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2 := by
          by_contra hnone; push_neg at hnone
          have hle0 : ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
              (gc i j + gr i j) * (extendTemps 0 0 v i - extendTemps 0 0 v j) ^ 2 ≤ 0 :=
            Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hnone i j
          linarith
        obtain ⟨i0, j0, hpos_edge⟩ := hex
        have hg_pos : 0 < gc i0 j0 + gr i0 j0 := by
          by_contra hle; push_neg at hle
          have h0 : gc i0 j0 + gr i0 j0 = 0 :=
            le_antisymm hle (add_nonneg (hgc_nonneg i0 j0) (hgr_nonneg i0 j0))
          rw [h0, zero_mul] at hpos_edge; exact lt_irrefl _ hpos_edge
        have hdiff_ne : extendTemps 0 0 v i0 ≠ extendTemps 0 0 v j0 := by
          intro heq; rw [heq, sub_self, sq, mul_zero, mul_zero] at hpos_edge; exact lt_irrefl _ hpos_edge
        have hval01 : ∀ k : Fin (N + 2),
            (extendTemps 0 0 v k = 1 ∧ ∃ a : Fin N, k = interiorNode a ∧ T k = T jmin) ∨
            (extendTemps 0 0 v k = 0 ∧ T jmin < T k) := by
          intro k
          by_cases hk0 : k = 0
          · right; subst hk0; exact ⟨extendTemps_zero 0 0 v, by rw [hT0]; linarith⟩
          · by_cases hkL : k = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
            · right; subst hkL; exact ⟨extendTemps_last 0 0 v, by rw [hTL]; exact hm_lt⟩
            · have hk_v0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
              have hk_vL : k.val ≠ N + 1 := fun h => hkL (Fin.ext h)
              let a : Fin N := ⟨k.val - 1, by omega⟩
              have ha : interiorNode a = k := by ext; simp [interiorNode, a]; omega
              rw [← ha, extendTemps_interior]
              dsimp only [v]
              by_cases hT : T (interiorNode a) = T jmin
              · left; refine ⟨by simp [hT], a, rfl, hT⟩
              · right; simp [hT]
                exact lt_of_le_of_ne (hjmin (interiorNode a) (Finset.mem_univ _)) (Ne.symm hT)
        have hex_int : ∃ (a : Fin N) (j : Fin (N + 2)),
            v a = 1 ∧ T (interiorNode a) = T jmin ∧ T jmin < T j ∧
            0 < gc (interiorNode a) j + gr (interiorNode a) j := by
          rcases hval01 i0 with ⟨hi1, a, rfl, hTi⟩ | ⟨hi0, hTi⟩
          · rcases hval01 j0 with ⟨hj1, _, _, _⟩ | ⟨_, hTj⟩
            · exact absurd (hi1.trans hj1.symm) hdiff_ne
            · refine ⟨a, j0, ?_, hTi, hTj, hg_pos⟩
              simp [v, hTi]
          · rcases hval01 j0 with ⟨_, a, rfl, hTj⟩ | ⟨hj0, _⟩
            · refine ⟨a, i0, ?_, hTj, hTi, ?_⟩
              · simp [v, hTj]
              · rw [hgc_symm, hgr_symm]; exact hg_pos
            · exact absurd (hi0.trans hj0.symm) hdiff_ne
        obtain ⟨a0, j1', hva0, hTa0, hTj1, hg_pos'⟩ := hex_int
        have hterm_np : ∀ a : Fin N, v a * ∑ i : Fin (N + 2),
            (gc (interiorNode a) i * (T (interiorNode a) - T i) +
             gr (interiorNode a) i * (T (interiorNode a) ^ 4 - T i ^ 4)) ≤ 0 := fun a => by
          dsimp only [v]
          split_ifs with hT
          · rw [one_mul]
            refine Finset.sum_nonpos fun i _ => add_nonpos ?_ ?_
            · exact mul_nonpos_of_nonneg_of_nonpos (hgc_nonneg _ _)
                (by linarith [hjmin i (Finset.mem_univ _)])
            · exact mul_nonpos_of_nonneg_of_nonpos (hgr_nonneg _ _)
                (sub_nonpos.mpr (hpow4_mono (hT_nn _) (by linarith [hjmin i (Finset.mem_univ _)])))
          · simp
        have hterm_neg : v a0 * ∑ i : Fin (N + 2),
            (gc (interiorNode a0) i * (T (interiorNode a0) - T i) +
             gr (interiorNode a0) i * (T (interiorNode a0) ^ 4 - T i ^ 4)) < 0 := by
          rw [hva0, one_mul]
          have hneg_sum : 0 < ∑ i : Fin (N + 2),
              (gc (interiorNode a0) i * (T i - T (interiorNode a0)) +
               gr (interiorNode a0) i * (T i ^ 4 - T (interiorNode a0) ^ 4)) := by
            refine Finset.sum_pos' (fun i _ => add_nonneg
              (mul_nonneg (hgc_nonneg _ _) (by linarith [hjmin i (Finset.mem_univ _)]))
              (mul_nonneg (hgr_nonneg _ _)
                (sub_nonneg.mpr (hpow4_mono (hT_nn _) (by linarith [hjmin i (Finset.mem_univ _)])))))
              ⟨j1', Finset.mem_univ _, ?_⟩
            have hd1 : 0 < T j1' - T (interiorNode a0) := by linarith
            have hd4 : 0 < T j1' ^ 4 - T (interiorNode a0) ^ 4 :=
              sub_pos.mpr (hpow4_strict (hT_nn _) (by linarith))
            rcases eq_or_lt_of_le (hgc_nonneg (interiorNode a0) j1') with hc0 | hcpos
            · have hrpos : 0 < gr (interiorNode a0) j1' := by linarith
              rw [← hc0, zero_mul, zero_add]
              exact mul_pos hrpos hd4
            · exact add_pos_of_pos_of_nonneg (mul_pos hcpos hd1)
                (mul_nonneg (hgr_nonneg _ _) (le_of_lt hd4))
          have hneg_eq : (∑ i : Fin (N + 2),
              (gc (interiorNode a0) i * (T (interiorNode a0) - T i) +
               gr (interiorNode a0) i * (T (interiorNode a0) ^ 4 - T i ^ 4))) =
              -(∑ i : Fin (N + 2),
                (gc (interiorNode a0) i * (T i - T (interiorNode a0)) +
                 gr (interiorNode a0) i * (T i ^ 4 - T (interiorNode a0) ^ 4))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        have hpos_neg : 0 < ∑ a : Fin N, -(v a * ∑ i : Fin (N + 2),
            (gc (interiorNode a) i * (T (interiorNode a) - T i) +
             gr (interiorNode a) i * (T (interiorNode a) ^ 4 - T i ^ 4))) :=
          Finset.sum_pos' (fun a _ => by linarith [hterm_np a])
            ⟨a0, Finset.mem_univ _, by linarith⟩
        rw [Finset.sum_neg_distrib] at hpos_neg
        linarith
      have hsum_zero : (∑ a : Fin N, v a * ∑ i : Fin (N + 2),
          (gc (interiorNode a) i * (T (interiorNode a) - T i) +
           gr (interiorNode a) i * (T (interiorNode a) ^ 4 - T i ^ 4))) = 0 := by
        refine Finset.sum_eq_zero fun a _ => by rw [hflux_int a, mul_zero]
      linarith
    exact fun j => ⟨hlower j, hupper j⟩
  refine ⟨fun x => by ring, fun a b ha hb => power_ineq_16_25 ha hb, hmax_princ, ?_, ?_⟩
  · -- (3) Nonlinear 16/25 MLI bound
    dsimp only
    let flux : Fin (N + 2) → ℝ := fun j =>
      ∑ i : Fin (N + 2), (gc j i * (T j - T i) + gr j i * (T j ^ 4 - T i ^ 4))
    have hsum_flux : ∑ j : Fin (N + 2), flux j = 0 := by
      have h1 : (∑ j : Fin (N + 2), flux j) =
          ∑ j : Fin (N + 2), ∑ i : Fin (N + 2), (gc j i * (T j - T i) + gr j i * (T j ^ 4 - T i ^ 4)) := rfl
      have hswap : (∑ j : Fin (N + 2), ∑ i : Fin (N + 2),
          (gc j i * (T j - T i) + gr j i * (T j ^ 4 - T i ^ 4))) =
          -(∑ j : Fin (N + 2), ∑ i : Fin (N + 2),
            (gc j i * (T j - T i) + gr j i * (T j ^ 4 - T i ^ 4))) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [hgc_symm i j, hgr_symm i j]; ring
      linarith
    have hfluxL : flux ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = -Q := by
      rw [sum_fin_add_two] at hsum_flux
      have hint0 : ∑ a : Fin N, flux (interiorNode a) = 0 :=
        Finset.sum_eq_zero fun a _ => hflux_int a
      have hf0 : flux 0 = Q := hflux0
      linarith
    have henergy_id : Q * (TH ^ 4 - TC ^ 4) =
        (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
          if i < j then gc i j * (T i - T j) * (T i ^ 4 - T j ^ 4) else 0) +
        (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
          if i < j then gr i j * (T i ^ 4 - T j ^ 4) ^ 2 else 0) := by
      have hLHS : ∑ j : Fin (N + 2), T j ^ 4 * flux j = Q * (TH ^ 4 - TC ^ 4) := by
        rw [sum_fin_add_two]
        have hint0 : ∑ a : Fin N, T (interiorNode a) ^ 4 * flux (interiorNode a) = 0 :=
          Finset.sum_eq_zero fun a _ => by dsimp only [flux]; rw [hflux_int a, mul_zero]
        have hf0 : flux 0 = Q := hflux0
        rw [hint0, add_zero, hT0, hTL, hf0, hfluxL]
        ring
      have hRHS : 2 * (∑ j : Fin (N + 2), T j ^ 4 * flux j) =
          (∑ i : Fin (N + 2), ∑ j : Fin (N + 2), gc i j * (T i - T j) * (T i ^ 4 - T j ^ 4)) +
          (∑ i : Fin (N + 2), ∑ j : Fin (N + 2), gr i j * (T i ^ 4 - T j ^ 4) ^ 2) := by
        have hswap : (∑ j : Fin (N + 2), T j ^ 4 * flux j) =
            ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
              -(T j ^ 4 * (gc i j * (T i - T j) + gr i j * (T i ^ 4 - T j ^ 4))) := by
          simp_rw [flux, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hgc_symm j i, hgr_symm j i]; ring
        have horig : (∑ j : Fin (N + 2), T j ^ 4 * flux j) =
            ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
              T i ^ 4 * (gc i j * (T i - T j) + gr i j * (T i ^ 4 - T j ^ 4)) := by
          simp_rw [flux, Finset.mul_sum]
        have h2 : 2 * (∑ j : Fin (N + 2), T j ^ 4 * flux j) =
            (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
              T i ^ 4 * (gc i j * (T i - T j) + gr i j * (T i ^ 4 - T j ^ 4))) +
            (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
              -(T j ^ 4 * (gc i j * (T i - T j) + gr i j * (T i ^ 4 - T j ^ 4)))) := by
          linarith
        rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hc2 := symm_sum_lt_eq_half (fun i j => gc i j * (T i - T j) * (T i ^ 4 - T j ^ 4))
        (fun i j => by rw [hgc_symm i j]; ring) (fun i => by ring)
      have hr2 := symm_sum_lt_eq_half (fun i j => gr i j * (T i ^ 4 - T j ^ 4) ^ 2)
        (fun i j => by rw [hgr_symm i j]; ring) (fun i => by ring)
      linarith
    have hd4_pos : 0 < TH ^ 4 - TC ^ 4 := sub_pos.mpr (hpow4_strict hTC hTC_lt)
    have hd52_pos : 0 < TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2) :=
      sub_pos.mpr (Real.rpow_lt_rpow hTC hTC_lt (by norm_num))
    let v52 : Fin N → ℝ := fun a =>
      (T (interiorNode a) ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) /
        (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2))
    let w4 : Fin N → ℝ := fun a =>
      (T (interiorNode a) ^ 4 - TC ^ 4) / (TH ^ 4 - TC ^ 4)
    have hv52_ext : ∀ i : Fin (N + 2),
        extendTemps 1 0 v52 i =
          (T i ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) /
            (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) := by
      intro i
      by_cases h0 : i = 0
      · subst h0; rw [extendTemps_zero, hT0, div_self (ne_of_gt hd52_pos)]
      · by_cases hL : i = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
        · subst hL; rw [extendTemps_last, hTL, sub_self, zero_div]
        · have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hvL : i.val ≠ N + 1 := fun h => hL (Fin.ext h)
          let a : Fin N := ⟨i.val - 1, by omega⟩
          have ha : interiorNode a = i := by ext; simp [interiorNode, a]; omega
          rw [← ha, extendTemps_interior]
    have hw4_ext : ∀ i : Fin (N + 2),
        extendTemps 1 0 w4 i = (T i ^ 4 - TC ^ 4) / (TH ^ 4 - TC ^ 4) := by
      intro i
      by_cases h0 : i = 0
      · subst h0; rw [extendTemps_zero, hT0, div_self (ne_of_gt hd4_pos)]
      · by_cases hL : i = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
        · subst hL; rw [extendTemps_last, hTL, sub_self, zero_div]
        · have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hvL : i.val ≠ N + 1 := fun h => hL (Fin.ext h)
          let a : Fin N := ⟨i.val - 1, by omega⟩
          have ha : interiorNode a = i := by ext; simp [interiorNode, a]; omega
          rw [← ha, extendTemps_interior]
    have hcond_lb : (16 / 25 : ℝ) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 * mliCond gc ≤
        ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
          if i < j then gc i j * (T i - T j) * (T i ^ 4 - T j ^ 4) else 0 := by
      have h1 : mliCond gc ≤ mliEnergy gc (extendTemps 1 0 v52) := mliCond_le gc hgc_nonneg v52
      have hscale : (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 * mliEnergy gc (extendTemps 1 0 v52) =
          ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
            if i < j then gc i j * (T i ^ ((5 : ℝ) / 2) - T j ^ ((5 : ℝ) / 2)) ^ 2 else 0 := by
        unfold mliEnergy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hv52_ext i, hv52_ext j]
        split_ifs
        · have hne := ne_of_gt hd52_pos
          field_simp [hne]; ring
        · ring
      have h2 : (16 / 25 : ℝ) * (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
            if i < j then gc i j * (T i ^ ((5 : ℝ) / 2) - T j ^ ((5 : ℝ) / 2)) ^ 2 else 0) ≤
          ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
            if i < j then gc i j * (T i - T j) * (T i ^ 4 - T j ^ 4) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · have hp := power_ineq_16_25 (hT_nn i) (hT_nn j)
          have hgc := hgc_nonneg i j
          nlinarith
        · simp
      have h3 : (16 / 25 : ℝ) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 * mliCond gc ≤
          (16 / 25 : ℝ) * ((TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 * mliEnergy gc (extendTemps 1 0 v52)) := by
        have : 0 ≤ (16 / 25 : ℝ) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 := by positivity
        nlinarith
      linarith
    have hrad_lb : (TH ^ 4 - TC ^ 4) ^ 2 * mliCond gr ≤
        ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
          if i < j then gr i j * (T i ^ 4 - T j ^ 4) ^ 2 else 0 := by
      have h1 : mliCond gr ≤ mliEnergy gr (extendTemps 1 0 w4) := mliCond_le gr hgr_nonneg w4
      have hscale : (TH ^ 4 - TC ^ 4) ^ 2 * mliEnergy gr (extendTemps 1 0 w4) =
          ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
            if i < j then gr i j * (T i ^ 4 - T j ^ 4) ^ 2 else 0 := by
        unfold mliEnergy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw4_ext i, hw4_ext j]
        split_ifs
        · have hne := ne_of_gt hd4_pos
          field_simp [hne]; ring
        · ring
      nlinarith
    have hmain_lb : (16 / 25 : ℝ) *
        ((TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 / (TH ^ 4 - TC ^ 4)) * mliCond gc +
        mliCond gr * (TH ^ 4 - TC ^ 4) ≤ Q := by
      have hmul : ((16 / 25 : ℝ) *
          ((TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 / (TH ^ 4 - TC ^ 4)) * mliCond gc +
          mliCond gr * (TH ^ 4 - TC ^ 4)) * (TH ^ 4 - TC ^ 4) ≤ Q * (TH ^ 4 - TC ^ 4) := by
        have hL_eq : ((16 / 25 : ℝ) *
            ((TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 / (TH ^ 4 - TC ^ 4)) * mliCond gc +
            mliCond gr * (TH ^ 4 - TC ^ 4)) * (TH ^ 4 - TC ^ 4) =
            (16 / 25 : ℝ) * (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 * mliCond gc +
            (TH ^ 4 - TC ^ 4) ^ 2 * mliCond gr := by
          have hne := ne_of_gt hd4_pos
          field_simp [hne]
        linarith
      exact le_of_mul_le_mul_right hmul hd4_pos
    have hGc_nn : 0 ≤ mliCond gc := by
      refine Real.sInf_nonneg ?_
      rintro val ⟨v, rfl⟩
      unfold mliEnergy
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact mul_nonneg (hgc_nonneg i j) (sq_nonneg _)
        · exact le_rfl
    have hratio : TH - TC ≤ (TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 / (TH ^ 4 - TC ^ 4) := by
      rw [le_div_iff₀ hd4_pos]
      exact power_ratio_ge_one hTC (le_of_lt hTC_lt)
    refine ⟨hmain_lb, ?_⟩
    have hcomp : (16 / 25 : ℝ) * (mliCond gc * (TH - TC)) ≤
        (16 / 25 : ℝ) * ((TH ^ ((5 : ℝ) / 2) - TC ^ ((5 : ℝ) / 2)) ^ 2 / (TH ^ 4 - TC ^ 4)) *
          mliCond gc := by
      have : 0 ≤ (16 / 25 : ℝ) * mliCond gc := by positivity
      nlinarith
    linarith
  · -- (4) Proportional nearest-neighbor chain zero-excess telescoping dichotomy
    intro c hc hchain hr_pos hprop
    let grEdge : Fin (N + 1) → ℝ := fun j =>
      gr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
    let edgeFlux : Fin (N + 1) → ℝ := fun j =>
      let i0 : Fin (N + 2) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let i1 : Fin (N + 2) := ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
      gc i0 i1 * (T i0 - T i1) + gr i0 i1 * (T i0 ^ 4 - T i1 ^ 4)
    have hedge_const : ∀ j : Fin (N + 1), edgeFlux j = Q := by
      have hind : ∀ k : ℕ, (hk : k < N + 1) → edgeFlux ⟨k, hk⟩ = Q := by
        intro k
        induction k with
        | zero =>
          intro hk
          rw [← hflux0]
          dsimp only [edgeFlux]
          symm
          rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (N + 2))]
          · rfl
          · intro i _ hne
            have h1 : (0 : Fin (N + 2)).val + 1 ≠ i.val := fun h => hne (Fin.ext h.symm)
            have h2 : i.val + 1 ≠ (0 : Fin (N + 2)).val := by simp
            obtain ⟨hgc0, hgr0⟩ := hchain 0 i ⟨h1, h2⟩
            simp [hgc0, hgr0]
          · intro h; exact absurd (Finset.mem_univ _) h
        | succ k ih =>
          intro hk
          have hk' : k < N + 1 := by omega
          have hprev := ih hk'
          let a : Fin N := ⟨k, by omega⟩
          have hnode := hflux_int a
          have hsplit : (∑ i : Fin (N + 2),
              (gc (interiorNode a) i * (T (interiorNode a) - T i) +
               gr (interiorNode a) i * (T (interiorNode a) ^ 4 - T i ^ 4))) =
              edgeFlux ⟨k + 1, hk⟩ - edgeFlux ⟨k, hk'⟩ := by
            let im : Fin (N + 2) := ⟨k, by omega⟩
            let ip : Fin (N + 2) := ⟨k + 2, by omega⟩
            have hne_mp : im ≠ ip := by
              intro h; have := congrArg Fin.val h; simp [im, ip] at this
            rw [Finset.sum_eq_add im ip hne_mp]
            · have hm_eq :
                gc (interiorNode a) im * (T (interiorNode a) - T im) +
                gr (interiorNode a) im * (T (interiorNode a) ^ 4 - T im ^ 4) =
                -edgeFlux ⟨k, hk'⟩ := by
                dsimp only [edgeFlux, interiorNode, a, im]
                rw [hgc_symm, hgr_symm]; ring
              have hp_eq :
                gc (interiorNode a) ip * (T (interiorNode a) - T ip) +
                gr (interiorNode a) ip * (T (interiorNode a) ^ 4 - T ip ^ 4) =
                edgeFlux ⟨k + 1, hk⟩ := by
                rfl
              linarith
            · intro i _ ⟨hne1, hne2⟩
              have h1 : (interiorNode a).val + 1 ≠ i.val := by
                intro h; apply hne2; ext; simp [ip, interiorNode, a] at h ⊢; omega
              have h2 : i.val + 1 ≠ (interiorNode a).val := by
                intro h; apply hne1; ext; simp [im, interiorNode, a] at h ⊢; omega
              obtain ⟨hgc0, hgr0⟩ := hchain (interiorNode a) i ⟨h1, h2⟩
              simp [hgc0, hgr0]
            · intro h; exact absurd (Finset.mem_univ im) h
            · intro h; exact absurd (Finset.mem_univ ip) h
          linarith
      exact fun j => hind j.val j.isLt
    have hdiv_step : ∀ j : Fin (N + 1),
        Q * (grEdge j)⁻¹ =
          c * (T ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
               T ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩) +
          (T ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ^ 4 -
           T ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ ^ 4) := fun j => by
      have hQ := hedge_const j
      dsimp only [edgeFlux, grEdge] at hQ ⊢
      rw [hprop] at hQ
      have hr0 : gr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ ≠ 0 := ne_of_gt (hr_pos j)
      rw [← hQ]
      field_simp [hr0]
    let Rtot : ℝ := ∑ j : Fin (N + 1), (grEdge j)⁻¹
    have hRtot_pos : 0 < Rtot :=
      Finset.sum_pos (fun j _ => inv_pos.mpr (hr_pos j)) Finset.univ_nonempty
    have htele_sum : Q * Rtot = c * (TH - TC) + (TH ^ 4 - TC ^ 4) := by
      have h1 : Q * Rtot = ∑ j : Fin (N + 1), Q * (grEdge j)⁻¹ := Finset.mul_sum _ _ _
      rw [h1]
      simp_rw [hdiv_step]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have htele1 : (∑ j : Fin (N + 1),
          (T ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
            T ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)) = TH - TC := by
        rw [fin_sum_telescope T, hT0, hTL]
      have htele4 : (∑ j : Fin (N + 1),
          (T ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ^ 4 -
            T ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ ^ 4)) = TH ^ 4 - TC ^ 4 := by
        rw [fin_sum_telescope (fun k => T k ^ 4), hT0, hTL]
      rw [htele1, htele4]
    have hGr_eq : mliCond gr = Rtot⁻¹ :=
      mliCond_chain gr hgr_symm (fun i j h => (hchain i j h).2) hr_pos
    have hGc_eq : mliCond gc = c * mliCond gr := by
      unfold mliCond
      have hE_scale : ∀ v : Fin N → ℝ,
          mliEnergy gc (extendTemps 1 0 v) = c * mliEnergy gr (extendTemps 1 0 v) := fun v => by
        unfold mliEnergy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hprop i j]
        split_ifs <;> ring
      simp_rw [hE_scale]
      have hset : {val : ℝ | ∃ θint : Fin N → ℝ, val = c * mliEnergy gr (extendTemps 1 0 θint)} =
          (fun x => c * x) '' {val : ℝ | ∃ θint : Fin N → ℝ, val = mliEnergy gr (extendTemps 1 0 θint)} := by
        ext val
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨θ, rfl⟩; exact ⟨_, ⟨θ, rfl⟩, rfl⟩
        · rintro ⟨x, ⟨θ, rfl⟩, rfl⟩; exact ⟨θ, rfl⟩
      rw [hset]
      have hne : ({val : ℝ | ∃ θint : Fin N → ℝ, val = mliEnergy gr (extendTemps 1 0 θint)}).Nonempty :=
        ⟨_, fun _ => 0, rfl⟩
      have hbdd : BddBelow {val : ℝ | ∃ θint : Fin N → ℝ, val = mliEnergy gr (extendTemps 1 0 θint)} := by
        refine ⟨0, ?_⟩
        rintro val ⟨v, rfl⟩
        unfold mliEnergy
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact mul_nonneg (hgr_nonneg i j) (sq_nonneg _)
          · exact le_rfl
      rcases eq_or_lt_of_le hc with rfl | hcpos
      · have hzero : (fun x : ℝ => (0 : ℝ) * x) ''
            {val : ℝ | ∃ θint : Fin N → ℝ, val = mliEnergy gr (extendTemps 1 0 θint)} = {0} := by
          ext val; simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, _, rfl⟩; rfl
          · rintro rfl; obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, rfl⟩
        rw [hzero, csInf_singleton, zero_mul]
      · exact ((OrderIso.mulLeft₀ c hcpos).map_csInf' hne hbdd).symm
    rw [hGc_eq, hGr_eq]
    have hR0 : Rtot ≠ 0 := ne_of_gt hRtot_pos
    calc Q = (Q * Rtot) * Rtot⁻¹ := by field_simp [hR0]
      _ = (c * (TH - TC) + (TH ^ 4 - TC ^ 4)) * Rtot⁻¹ := by rw [htele_sum]
      _ = c * Rtot⁻¹ * (TH - TC) + Rtot⁻¹ * (TH ^ 4 - TC ^ 4) := by ring

/-- **Theorem 4(c) (`thm:mli`, eq. `eq:mli_jensen`):
Spectral-selectivity Jensen bound and discrete-vs-continuous shield crossover.**
1. For `N` ideal parallel non-gray vacuum shields with positive spectral gap resistances
   `r_{j,ν} ≥ 1` and Planck-weighted averages `r̄_j = W_tot⁻¹ ∫ π w_ν r_{j,ν} dν`,
   the series conductance satisfies `G_{MLI,vac} ≥ W_tot A / ∑_j r̄_j`.
2. Comparing `N` equal gray diffuse vacuum shields of emissivity `ε_s ∈ (0, 1]` between walls
   of emissivity `ε_w ∈ (0, 1]` against a continuous gray medium of optical depths `τ_tr, τ_S`:
   - (i) if `N (2/ε_s - 1) > τ_S`, then `G_{MLI,vac} < G_coupled` whenever `G_coupled` obeys
     the streaming-kernel lower bound;
   - (ii) if `(3/4) τ_tr > N (2/ε_s - 1)`, then `G_{rad,scat} < G_{MLI,vac}` whenever
     `G_{rad,scat}` obeys the isotropic `κ = 0` primal upper bound. -/
theorem thm4c_mli_jensen_and_crossover
    {Freq : Type*} [MeasurableSpace Freq] (μF : Measure Freq)
    (N : ℕ) {A Wtot : ℝ} (hA : 0 < A) (hWtot : 0 < Wtot)
    (w : Freq → ℝ) (hw_pos : ∀ ν, 0 < w ν)
    (hw_int : Integrable (fun ν => Real.pi * w ν) μF)
    (hWtot_eq : ∫ ν, Real.pi * w ν ∂μF = Wtot)
    (r : Fin (N + 1) → Freq → ℝ)
    (hr_ge : ∀ j ν, 1 ≤ r j ν)
    (hr_int : ∀ j, Integrable (fun ν => Real.pi * w ν * r j ν) μF)
    (hr_inv_int : ∀ j, Integrable (fun ν => Real.pi * w ν / r j ν) μF) :
    let Gr : Fin (N + 1) → ℝ := fun j => A * ∫ ν, Real.pi * w ν / r j ν ∂μF
    let rBar : Fin (N + 1) → ℝ := fun j => (1 / Wtot) * ∫ ν, Real.pi * w ν * r j ν ∂μF
    let GmliVac : ℝ := (∑ j : Fin (N + 1), (Gr j)⁻¹)⁻¹
    Wtot * A / (∑ j : Fin (N + 1), rBar j) ≤ GmliVac ∧
    (∀ (εs εw τS τtr Gcoupled GradScat : ℝ),
      εs ∈ Ioc (0 : ℝ) 1 → εw ∈ Ioc (0 : ℝ) 1 → 0 ≤ τS → 0 ≤ τtr →
      let Gshields := Wtot * A / (2 / εw - 1 + (N : ℝ) * (2 / εs - 1))
      ((N : ℝ) * (2 / εs - 1) > τS →
        Wtot * A / (2 / εw - 1 + τS) ≤ Gcoupled → Gshields < Gcoupled) ∧
      ((3 / 4 : ℝ) * τtr > (N : ℝ) * (2 / εs - 1) →
        GradScat ≤ Wtot * A / (2 / εw - 1 + (3 / 4) * τtr) → GradScat < Gshields)) := by
  dsimp only
  let Gr : Fin (N + 1) → ℝ := fun j => A * ∫ ν, Real.pi * w ν / r j ν ∂μF
  let rBar : Fin (N + 1) → ℝ := fun j => (1 / Wtot) * ∫ ν, Real.pi * w ν * r j ν ∂μF
  have hr_pos : ∀ j ν, 0 < r j ν := fun j ν => lt_of_lt_of_le zero_lt_one (hr_ge j ν)
  have hμ_ne : μF Set.univ ≠ 0 := by
    intro h0
    have hz : μF = 0 := Measure.measure_univ_eq_zero.mp h0
    have : ∫ ν, Real.pi * w ν ∂μF = 0 := by simp [hz]
    linarith
  have hrBar_ge_one : ∀ j, 1 ≤ rBar j := fun j => by
    dsimp only [rBar]
    have h1 : Wtot ≤ ∫ ν, Real.pi * w ν * r j ν ∂μF := by
      rw [← hWtot_eq]
      refine integral_mono hw_int (hr_int j) fun ν => ?_
      have hw : 0 ≤ Real.pi * w ν := le_of_lt (mul_pos Real.pi_pos (hw_pos ν))
      nlinarith [hr_ge j ν]
    have hW0 : Wtot ≠ 0 := ne_of_gt hWtot
    calc (1 : ℝ) = (1 / Wtot) * Wtot := by field_simp [hW0]
      _ ≤ (1 / Wtot) * ∫ ν, Real.pi * w ν * r j ν ∂μF :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hrBar_pos : ∀ j, 0 < rBar j := fun j => lt_of_lt_of_le zero_lt_one (hrBar_ge_one j)
  have hGr_pos : ∀ j, 0 < Gr j := fun j => by
    dsimp only [Gr]
    refine mul_pos hA ?_
    rw [integral_pos_iff_support_of_nonneg (fun ν => le_of_lt (div_pos (mul_pos Real.pi_pos (hw_pos ν)) (hr_pos j ν))) (hr_inv_int j)]
    have hsupp : Function.support (fun ν => Real.pi * w ν / r j ν) = Set.univ := by
      ext ν; exact ⟨fun _ => trivial, fun _ => ne_of_gt (div_pos (mul_pos Real.pi_pos (hw_pos ν)) (hr_pos j ν))⟩
    rw [hsupp]
    exact pos_iff_ne_zero.mpr hμ_ne
  -- Cauchy-Schwarz per gap: Wtot² ≤ (∫ π w r_j) * (∫ π w / r_j)
  have hgap_cs : ∀ j, Wtot * A / rBar j ≤ Gr j := fun j => by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ν, Real.pi * w ν * r j ν ∂μF) - 2 * t * Wtot +
        (∫ ν, Real.pi * w ν / r j ν ∂μF) := fun t => by
      have hpt : ∀ ν, 0 ≤ t ^ 2 * (Real.pi * w ν * r j ν) - 2 * t * (Real.pi * w ν) +
          (Real.pi * w ν / r j ν) := fun ν => by
        have hw : 0 < Real.pi * w ν := mul_pos Real.pi_pos (hw_pos ν)
        have hr : 0 < r j ν := hr_pos j ν
        have hsq : 0 ≤ (t * r j ν - 1) ^ 2 * (Real.pi * w ν / r j ν) := by positivity
        have hid : t ^ 2 * (Real.pi * w ν * r j ν) - 2 * t * (Real.pi * w ν) +
            (Real.pi * w ν / r j ν) = (t * r j ν - 1) ^ 2 * (Real.pi * w ν / r j ν) := by
          have hr0 : r j ν ≠ 0 := ne_of_gt hr
          field_simp [hr0]; ring
        linarith
      have hsub_int : Integrable (fun ν => t ^ 2 * (Real.pi * w ν * r j ν) - 2 * t * (Real.pi * w ν)) μF :=
        ((hr_int j).const_mul (t ^ 2)).sub (hw_int.const_mul (2 * t))
      have hnn : 0 ≤ ∫ ν, ((t ^ 2 * (Real.pi * w ν * r j ν) - 2 * t * (Real.pi * w ν)) +
          (Real.pi * w ν / r j ν)) ∂μF := integral_nonneg hpt
      have hadd := integral_add hsub_int (hr_inv_int j)
      have hsub := integral_sub ((hr_int j).const_mul (t ^ 2)) (hw_int.const_mul (2 * t))
      have hcm1 : (∫ ν, t ^ 2 * (Real.pi * w ν * r j ν) ∂μF) =
          t ^ 2 * ∫ ν, Real.pi * w ν * r j ν ∂μF := integral_const_mul _ _
      have hcm2 : (∫ ν, 2 * t * (Real.pi * w ν) ∂μF) =
          2 * t * ∫ ν, Real.pi * w ν ∂μF := integral_const_mul _ _
      rw [hadd, hsub, hcm1, hcm2, hWtot_eq] at hnn
      exact hnn
    set I1 := ∫ ν, Real.pi * w ν * r j ν ∂μF
    set I2 := ∫ ν, Real.pi * w ν / r j ν ∂μF
    have hI1_pos : 0 < I1 := by
      have hbar_eq : rBar j = I1 / Wtot := by dsimp only [rBar, I1]; ring
      have hbar_pos := hrBar_pos j
      rw [hbar_eq, div_pos_iff_of_pos_right hWtot] at hbar_pos
      exact hbar_pos
    have h1 := hquad (Wtot / I1)
    have hI1_ne : I1 ≠ 0 := ne_of_gt hI1_pos
    have hsimpl : (Wtot / I1) ^ 2 * I1 - 2 * (Wtot / I1) * Wtot + I2 = I2 - Wtot ^ 2 / I1 := by
      field_simp [hI1_ne]; ring
    rw [hsimpl] at h1
    have hW2 : Wtot ^ 2 / I1 ≤ I2 := by linarith
    have hrBar_eq : Wtot / rBar j = Wtot ^ 2 / I1 := by
      dsimp only [rBar, I1]
      have hW0 : Wtot ≠ 0 := ne_of_gt hWtot
      field_simp [hW0, hI1_ne]
    dsimp only [Gr]
    calc Wtot * A / rBar j = A * (Wtot / rBar j) := by ring
      _ = A * (Wtot ^ 2 / I1) := by rw [hrBar_eq]
      _ ≤ A * I2 := mul_le_mul_of_nonneg_left hW2 (le_of_lt hA)
  constructor
  · have hsum_inv_le : (∑ j : Fin (N + 1), (Gr j)⁻¹) ≤
        (∑ j : Fin (N + 1), rBar j) / (Wtot * A) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : (Gr j)⁻¹ ≤ (Wtot * A / rBar j)⁻¹ :=
        inv_anti₀ (div_pos (mul_pos hWtot hA) (hrBar_pos j)) (hgap_cs j)
      simpa [inv_div] using h1
    have hsum_Gr_pos : 0 < ∑ j : Fin (N + 1), (Gr j)⁻¹ :=
      Finset.sum_pos (fun j _ => inv_pos.mpr (hGr_pos j)) Finset.univ_nonempty
    have hinv := inv_anti₀ hsum_Gr_pos hsum_inv_le
    rw [inv_div] at hinv
    exact hinv
  · intro εs εw τS τtr Gcoupled GradScat hεs hεw hτS hτtr
    have h2εw : 1 ≤ 2 / εw - 1 := by
      have h1 : 1 ≤ 1 / εw := (one_le_div hεw.1).mpr hεw.2
      have h2 : 2 / εw = 2 * (1 / εw) := by ring
      linarith
    have h2εs : 1 ≤ 2 / εs - 1 := by
      have h1 : 1 ≤ 1 / εs := (one_le_div hεs.1).mpr hεs.2
      have h2 : 2 / εs = 2 * (1 / εs) := by ring
      linarith
    have hnum_pos : 0 < Wtot * A := mul_pos hWtot hA
    have hden_sh_pos : 0 < 2 / εw - 1 + (N : ℝ) * (2 / εs - 1) := by positivity
    constructor
    · intro hgt hle
      have hden_cont_pos : 0 < 2 / εw - 1 + τS := by linarith
      have hlt : Wtot * A / (2 / εw - 1 + (N : ℝ) * (2 / εs - 1)) <
          Wtot * A / (2 / εw - 1 + τS) :=
        div_lt_div_of_pos_left hnum_pos hden_cont_pos (by linarith)
      linarith
    · intro hgt hle
      have hlt : Wtot * A / (2 / εw - 1 + (3 / 4) * τtr) <
          Wtot * A / (2 / εw - 1 + (N : ℝ) * (2 / εs - 1)) :=
        div_lt_div_of_pos_left hnum_pos hden_sh_pos (by linarith)
      linarith

end RadiativeConductiveFiveLaws
