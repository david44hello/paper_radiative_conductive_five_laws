-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
import Mathlib.Tactic

/-!
# Theorem 2(a): 3D Periodic Composites, Loewner Bounds, and Hashin–Shtrikman Ceiling

Formalizes Theorem 2(a) (`thm:composite`, eqs. `eq:hom_loewner`, `eq:HS_upper`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal Matrix

namespace RadiativeConductiveFiveLaws

private lemma matQuad_eq_dotProduct_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    matQuad M (WithLp.toLp 2 v) = star v ⬝ᵥ M.mulVec v := by
  simp only [matQuad, matBilin, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change v i * M i j * v j = v i * (M i j * v j)
  ring

private lemma matQuad_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) (e : E3) :
    matQuad (A - B) e = matQuad A e - matQuad B e := by
  simp only [matQuad, matBilin, Matrix.sub_apply]
  have h1 : ∀ i j : Fin 3, e i * (A i j - B i j) * e j = e i * A i j * e j - e i * B i j * e j := by
    intro i j; ring
  simp_rw [h1, Finset.sum_sub_distrib]

private lemma matQuad_add (A B : Matrix (Fin 3) (Fin 3) ℝ) (e : E3) :
    matQuad (A + B) e = matQuad A e + matQuad B e := by
  simp only [matQuad, matBilin, Matrix.add_apply]
  have h1 : ∀ i j : Fin 3, e i * (A i j + B i j) * e j = e i * A i j * e j + e i * B i j * e j := by
    intro i j; ring
  simp_rw [h1, Finset.sum_add_distrib]

private lemma posSemidef_of_matQuad_nonneg {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hSym : M.IsSymm) (hNonneg : ∀ e : E3, 0 ≤ matQuad M e) : M.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hSym i) j
  · rw [← matQuad_eq_dotProduct_mulVec]
    exact hNonneg (WithLp.toLp 2 v)

private lemma bddBelow_cond {Freq : Type*} [MeasurableSpace Freq] (P : PeriodicCellSystem Freq) (e : E3) :
    BddBelow {val : ℝ | ∃ wVal wGrad, P.IsH1per wVal wGrad ∧
      val = ∫ y in P.Y, matQuad (P.kc y) (e + wGrad y)} := by
  refine ⟨0, ?_⟩
  rintro val ⟨wVal, wGrad, _, rfl⟩
  exact integral_nonneg fun y =>
    le_trans (mul_nonneg (le_of_lt P.kmin_pos) (sq_nonneg _)) (P.kc_elliptic y (e + wGrad y)).1

private lemma bddBelow_rad {Freq : Type*} [MeasurableSpace Freq] (P : PeriodicCellSystem Freq) (e : E3) :
    BddBelow {val : ℝ | ∃ wVal wGrad, P.IsH1per wVal wGrad ∧
      val = ∫ y in P.Y, P.kR y * ‖e + wGrad y‖ ^ 2} := by
  refine ⟨0, ?_⟩
  rintro val ⟨wVal, wGrad, _, rfl⟩
  exact integral_nonneg fun y => mul_nonneg (le_of_lt (P.kR_pos y)) (sq_nonneg _)

private lemma bddBelow_ross {Freq : Type*} [MeasurableSpace Freq] (P : PeriodicCellSystem Freq) (e : E3) :
    BddBelow {val : ℝ | ∃ wVal wGrad, P.IsH1per wVal wGrad ∧
      val = ∫ y in P.Y, (matQuad (P.kc y) (e + wGrad y) + P.kR y * ‖e + wGrad y‖ ^ 2)} := by
  refine ⟨0, ?_⟩
  rintro val ⟨wVal, wGrad, _, rfl⟩
  exact integral_nonneg fun y =>
    add_nonneg
      (le_trans (mul_nonneg (le_of_lt P.kmin_pos) (sq_nonneg _)) (P.kc_elliptic y (e + wGrad y)).1)
      (mul_nonneg (le_of_lt (P.kR_pos y)) (sq_nonneg _))

private lemma bddBelow_radEq {Freq : Type*} [MeasurableSpace Freq] (P : PeriodicCellSystem Freq) (e : E3) :
    BddBelow {val : ℝ | ∃ wVal wGrad t, P.IsH1per wVal wGrad ∧ P.IsRadAdm e wVal wGrad t ∧
      val = P.EradCell e wVal t} := by
  refine ⟨0, ?_⟩
  rintro val ⟨wVal, wGrad, t, _, ht, rfl⟩
  exact P.EradCell_nonneg_all e wVal wGrad t ht

private lemma bddBelow_cell {Freq : Type*} [MeasurableSpace Freq] (P : PeriodicCellSystem Freq) (e : E3) :
    BddBelow {val : ℝ | ∃ wVal wGrad t, P.IsH1per wVal wGrad ∧ P.IsRadAdm e wVal wGrad t ∧
      val = (∫ y in P.Y, matQuad (P.kc y) (e + wGrad y)) + P.EradCell e wVal t} := by
  refine ⟨0, ?_⟩
  rintro val ⟨wVal, wGrad, t, _, ht, rfl⟩
  exact add_nonneg
    (integral_nonneg fun y =>
      le_trans (mul_nonneg (le_of_lt P.kmin_pos) (sq_nonneg _)) (P.kc_elliptic y (e + wGrad y)).1)
    (P.EradCell_nonneg_all e wVal wGrad t ht)

/-- **Theorem 2(a) (`thm:composite`, eqs. `eq:hom_loewner`, `eq:HS_upper`):**
1. For a `Y`-periodic 3D composite `P` with symmetric effective tensors `K_hom(k_c)`,
   `K_hom(k_R I)`, `K_hom(k_c + k_R I)`, `K_cell`, `K_{rad,eq}`, and Wiener mean `K_W`,
   the Loewner inequalities
   `K_hom(k_c) + K_{rad,eq} ⪯ K_cell ⪯ K_hom(k_c + k_R I) ⪯ K_W`
   and `K_hom(k_c) + K_hom(k_R I) ⪯ K_hom(k_c + k_R I)` hold.
2. Equality `e · (K_hom(k_c) + K_hom(k_R I)) e = e · K_hom(k_c + k_R I) e` forces any
   minimizing corrector of `K_hom(k_c + k_R I)` to simultaneously attain `K_hom(k_c)` and
   `K_hom(k_R I)`.
3. For macroscopically isotropic two-phase composites with total phase conductivities
   `k_1, k_2 > 0` and volume fraction `φ ∈ [0, 1]`, given the classical Hashin–Shtrikman (1962)
   pure-elliptic upper bound `k_hom(k_c + k_R) ≤ k_{HS}^+(k_1, k_2, φ)`, the coupled isotropic
   conductivity satisfies `k_cell ≤ k_{HS}^+(k_1, k_2, φ) ≤ (1 - φ) k_1 + φ k_2`, with
   `k_{HS}^+(k, k, φ) = k`. -/
theorem thm2a_periodic_composite_and_hs {Freq : Type*} [MeasurableSpace Freq]
    (P : PeriodicCellSystem Freq)
    (KhomCond KhomRad KhomRoss Kcell KradEq Kwiener : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymCond : KhomCond.IsSymm) (hSymRad : KhomRad.IsSymm) (hSymRoss : KhomRoss.IsSymm)
    (hSymCell : Kcell.IsSymm) (hSymRadEq : KradEq.IsSymm) (hSymW : Kwiener.IsSymm)
    (hQuadCond : ∀ e, matQuad KhomCond e = P.KhomCondQuad e)
    (hQuadRad : ∀ e, matQuad KhomRad e = P.KhomRadQuad e)
    (hQuadRoss : ∀ e, matQuad KhomRoss e = P.KhomRossQuad e)
    (hQuadCell : ∀ e, matQuad Kcell e = P.KcellQuad e)
    (hQuadRadEq : ∀ e, matQuad KradEq e = P.KradEqQuad e)
    (hQuadW : ∀ e, matQuad Kwiener e = P.KwienerQuad e)
    (hNonempty : ∀ e, ∃ wVal wGrad t, P.IsH1per wVal wGrad ∧ P.IsRadAdm e wVal wGrad t) :
    (Kcell - (KhomCond + KradEq)).PosSemidef ∧
    (KhomRoss - Kcell).PosSemidef ∧
    (Kwiener - KhomRoss).PosSemidef ∧
    (KhomRoss - (KhomCond + KhomRad)).PosSemidef ∧
    (∀ (e : E3) (wRossVal : E3 → ℝ) (wRossGrad : E3 → E3),
      P.IsH1per wRossVal wRossGrad →
      (∫ y in P.Y, (matQuad (P.kc y) (e + wRossGrad y) + P.kR y * ‖e + wRossGrad y‖ ^ 2)) =
        P.KhomRossQuad e →
      P.KhomCondQuad e + P.KhomRadQuad e = P.KhomRossQuad e →
      (∫ y in P.Y, matQuad (P.kc y) (e + wRossGrad y)) = P.KhomCondQuad e ∧
      (∫ y in P.Y, P.kR y * ‖e + wRossGrad y‖ ^ 2) = P.KhomRadQuad e) ∧
    (∀ k1 k2 φ kcell khomRoss : ℝ, 0 < k1 → 0 < k2 → φ ∈ Icc (0 : ℝ) 1 →
      kcell ≤ khomRoss → khomRoss ≤ kHSUpper k1 k2 φ →
      kcell ≤ kHSUpper k1 k2 φ ∧
      kHSUpper k1 k2 φ ≤ (1 - φ) * k1 + φ * k2 ∧
      kHSUpper k1 k1 φ = k1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) K_hom(k_c) + K_{rad,eq} ⪯ K_cell
    refine posSemidef_of_matQuad_nonneg (hSymCell.sub (hSymCond.add hSymRadEq)) fun e => ?_
    rw [matQuad_sub, matQuad_add, hQuadCell, hQuadCond, hQuadRadEq]
    suffices h : P.KhomCondQuad e + P.KradEqQuad e ≤ P.KcellQuad e by linarith
    obtain ⟨w0, g0, t0, hw0, ht0⟩ := hNonempty e
    refine le_csInf ⟨_, w0, g0, t0, hw0, ht0, rfl⟩ ?_
    rintro val ⟨wVal, wGrad, t, hw, ht, rfl⟩
    have h1 : P.KhomCondQuad e ≤ ∫ y in P.Y, matQuad (P.kc y) (e + wGrad y) :=
      csInf_le (bddBelow_cond P e) ⟨wVal, wGrad, hw, rfl⟩
    have h2 : P.KradEqQuad e ≤ P.EradCell e wVal t :=
      csInf_le (bddBelow_radEq P e) ⟨wVal, wGrad, t, hw, ht, rfl⟩
    linarith
  · -- (2) K_cell ⪯ K_hom(k_c + k_R I)
    refine posSemidef_of_matQuad_nonneg (hSymRoss.sub hSymCell) fun e => ?_
    rw [matQuad_sub, hQuadRoss, hQuadCell]
    suffices h : P.KcellQuad e ≤ P.KhomRossQuad e by linarith
    refine le_csInf ⟨_, fun _ => 0, fun _ => 0, P.zero_mem_H1per, rfl⟩ ?_
    rintro val ⟨wVal, wGrad, hw, rfl⟩
    obtain ⟨t, ht, hErad⟩ := P.lte_trial e wVal wGrad hw
    have hcell_le : P.KcellQuad e ≤
        (∫ y in P.Y, matQuad (P.kc y) (e + wGrad y)) + P.EradCell e wVal t :=
      csInf_le (bddBelow_cell P e) ⟨wVal, wGrad, t, hw, ht, rfl⟩
    rw [hErad, ← integral_add (P.int_cell e wVal wGrad hw).1 (P.int_cell e wVal wGrad hw).2] at hcell_le
    exact hcell_le
  · -- (3) K_hom(k_c + k_R I) ⪯ K_W
    refine posSemidef_of_matQuad_nonneg (hSymW.sub hSymRoss) fun e => ?_
    rw [matQuad_sub, hQuadW, hQuadRoss]
    suffices h : P.KhomRossQuad e ≤ P.KwienerQuad e by linarith
    refine csInf_le (bddBelow_ross P e) ⟨fun _ => 0, fun _ => 0, P.zero_mem_H1per, ?_⟩
    simp [PeriodicCellSystem.KwienerQuad]
  · -- (4) K_hom(k_c) + K_hom(k_R I) ⪯ K_hom(k_c + k_R I)
    refine posSemidef_of_matQuad_nonneg (hSymRoss.sub (hSymCond.add hSymRad)) fun e => ?_
    rw [matQuad_sub, matQuad_add, hQuadRoss, hQuadCond, hQuadRad]
    suffices h : P.KhomCondQuad e + P.KhomRadQuad e ≤ P.KhomRossQuad e by linarith
    refine le_csInf ⟨_, fun _ => 0, fun _ => 0, P.zero_mem_H1per, rfl⟩ ?_
    rintro val ⟨wVal, wGrad, hw, rfl⟩
    rw [integral_add (P.int_cell e wVal wGrad hw).1 (P.int_cell e wVal wGrad hw).2]
    have h1 : P.KhomCondQuad e ≤ ∫ y in P.Y, matQuad (P.kc y) (e + wGrad y) :=
      csInf_le (bddBelow_cond P e) ⟨wVal, wGrad, hw, rfl⟩
    have h2 : P.KhomRadQuad e ≤ ∫ y in P.Y, P.kR y * ‖e + wGrad y‖ ^ 2 :=
      csInf_le (bddBelow_rad P e) ⟨wVal, wGrad, hw, rfl⟩
    linarith
  · -- (5) Equality characterization
    intro e wRossVal wRossGrad hw hRossEq hSumEq
    rw [integral_add (P.int_cell e wRossVal wRossGrad hw).1 (P.int_cell e wRossVal wRossGrad hw).2]
      at hRossEq
    have h1 : P.KhomCondQuad e ≤ ∫ y in P.Y, matQuad (P.kc y) (e + wRossGrad y) :=
      csInf_le (bddBelow_cond P e) ⟨wRossVal, wRossGrad, hw, rfl⟩
    have h2 : P.KhomRadQuad e ≤ ∫ y in P.Y, P.kR y * ‖e + wRossGrad y‖ ^ 2 :=
      csInf_le (bddBelow_rad P e) ⟨wRossVal, wRossGrad, hw, rfl⟩
    constructor <;> linarith
  · -- (6) Hashin-Shtrikman upper bound, Wiener comparison, and equal-phase limit
    intro k1 k2 φ kcell khomRoss hk1 hk2 hφ hle1 hle2
    refine ⟨le_trans hle1 hle2, ?_, ?_⟩
    · rcases hφ with ⟨hφ0, hφ1⟩
      unfold kHSUpper
      by_cases h12 : k1 ≤ k2
      · simp only [max_eq_right h12, min_eq_left h12, h12, ↓reduceIte]
        have hden : 0 < 1 + φ * (k1 - k2) / (3 * k2) := by
          have : 0 < 3 * k2 + φ * (k1 - k2) := by nlinarith
          have hk2' : 0 < 3 * k2 := by linarith
          calc (0 : ℝ) < (3 * k2 + φ * (k1 - k2)) / (3 * k2) := div_pos this hk2'
            _ = 1 + φ * (k1 - k2) / (3 * k2) := by field_simp
        rw [← le_sub_iff_add_le', div_le_iff₀ hden]
        have h3k2 : 0 < 3 * k2 := by linarith
        have hdiff : ((1 - φ) * k1 + φ * k2 - k2) * (1 + φ * (k1 - k2) / (3 * k2)) -
            (1 - φ) * (k1 - k2) = (1 - φ) * φ * (k1 - k2) ^ 2 / (3 * k2) := by
          field_simp; ring
        have hnn : 0 ≤ (1 - φ) * φ * (k1 - k2) ^ 2 / (3 * k2) :=
          div_nonneg (mul_nonneg (mul_nonneg (by linarith) hφ0) (sq_nonneg _)) (le_of_lt h3k2)
        linarith
      · have h12lt : k2 < k1 := lt_of_not_ge h12
        simp only [max_eq_left (le_of_lt h12lt), min_eq_right (le_of_lt h12lt), h12, ↓reduceIte]
        have hden : 0 < 1 + (1 - φ) * (k2 - k1) / (3 * k1) := by
          have : 0 < 3 * k1 + (1 - φ) * (k2 - k1) := by nlinarith
          have hk1' : 0 < 3 * k1 := by linarith
          calc (0 : ℝ) < (3 * k1 + (1 - φ) * (k2 - k1)) / (3 * k1) := div_pos this hk1'
            _ = 1 + (1 - φ) * (k2 - k1) / (3 * k1) := by field_simp
        rw [← le_sub_iff_add_le', div_le_iff₀ hden]
        have h3k1 : 0 < 3 * k1 := by linarith
        have hdiff : ((1 - φ) * k1 + φ * k2 - k1) * (1 + (1 - φ) * (k2 - k1) / (3 * k1)) -
            (1 - (1 - φ)) * (k2 - k1) = (1 - φ) * φ * (k2 - k1) ^ 2 / (3 * k1) := by
          field_simp; ring
        have hnn : 0 ≤ (1 - φ) * φ * (k2 - k1) ^ 2 / (3 * k1) :=
          div_nonneg (mul_nonneg (mul_nonneg (by linarith) hφ0) (sq_nonneg _)) (le_of_lt h3k1)
        linarith
    · simp [kHSUpper]

end RadiativeConductiveFiveLaws
