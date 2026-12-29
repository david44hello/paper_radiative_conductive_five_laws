-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
public import RadiativeConductiveFiveLaws.Proofs.MasterLemma
import Mathlib.Tactic

/-!
# Theorem 1: Universal 3D Super-Additivity, 3D Rosseland Ceiling, and All-Regime Slab Bridge

Formalizes Theorem 1 (`thm:bridge`, Section 3):
- Part 1a (`thm1a_universal_3d_sandwich`, eq. `eq:thm1a`):
  `G_cond + G_{rad,eq} ≤ G_coupled ≤ G^{3D}_{Rosseland}` + strict super-additivity criterion.
- Part 1b (`thm1b_slab_enclosure`, eq. `eq:slab_enclosure`):
  Closed-form all-regime two-sided slab enclosure `K(γ_dual, h_w^dual)` / streaming kernel vs
  `K(γ_BL, h_w) ≤ k_c + k_R`.
- Part 1b mirror collapse & noncommuting limits (`thm1b_mirror_and_noncommuting_limits`,
  eqs. `eq:mirror_collapse`, `eq:noncommuting_limits`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeConductiveFiveLaws

set_option maxHeartbeats 2000000

private lemma sphere_finite_thm1 : IsFiniteMeasure sphereSurf := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have h' := sphereSurf_univ
  rw [h, ENNReal.toReal_top] at h'
  linarith [Real.pi_pos]

private lemma lte_wall_zero
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (θ : H1Field Bdry)
    (hθ : S.IsH1bc θ) (ν : Freq) :
    S.Bwall ν θ.toWField = 0 := by
  have hm : MeasurableSet S.ΓD :=
    S.measurableSet_ΓH.union S.measurableSet_ΓC
  have hwall :
      (∫ b in S.ΓD,
        2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) (θ.toWField.tr b) - S.θw b) ^ 2 ∂S.μB) =
      ∫ _b in S.ΓD, (0 : ℝ) ∂S.μB := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := S.μB) hm] with b hb
    simp [H1Field.toWField, lambertAvg_const, S.H1bc_tr θ hθ b hb]
  unfold CoupledLinearSystem.Bwall
  rw [hwall]
  simp [lambertFluct, H1Field.toWField, lambertAvg_const]

private lemma lte_freq_eq
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (θ : H1Field Bdry)
    (hθ : S.IsH1bc θ) (v : E3 → S2 → ℝ) (ν : Freq) :
    S.EradFreq θ θ.toWField v ν =
      ∫ x in S.Ω, ∫ Ω : S2, (v x Ω) ^ 2 ∂sphereSurf := by
  rw [CoupledLinearSystem.EradFreq, lte_wall_zero S θ hθ ν]
  simp only [H1Field.toWField, CoupledLinearSystem.Pscat,
    S.Pscat_const, sub_self, mul_zero]
  simp

private lemma dipole_csqrtM_energy
    {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry) (ν : Freq) (x : E3) (a : E3)
    (hβ : 0 < S.βtr ν x) :
    let v : S2 → ℝ := fun Ω => (1 / S.βtr ν x) * S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) a) Ω
    (∀ Ω, v (negS2 Ω) = -v Ω) ∧
    (∀ Ω, S.CsqrtM ν x v Ω = inner ℝ (Ω : E3) a) ∧
    (∫ Ω : S2, (v Ω) ^ 2 ∂sphereSurf) = (4 * Real.pi / (3 * S.βtr ν x)) * ‖a‖ ^ 2 := by
  intro v
  have hodd_dip : ∀ ω : S2, inner ℝ (negS2 ω : E3) a = -inner ℝ (ω : E3) a := by
    intro ω; change inner ℝ (-(ω : E3)) a = -inner ℝ (ω : E3) a; rw [inner_neg_left]
  refine ⟨?_, ?_, ?_⟩
  · intro Ω
    dsimp only [v]
    rw [S.CsqrtM_odd ν x _ (isL2S2_dipole a) hodd_dip Ω]
    ring
  · intro Ω
    dsimp only [v]
    rw [S.CsqrtM_smul ν x (1 / S.βtr ν x) _ (S.CsqrtM_L2 ν x _ (isL2S2_dipole a)) Ω,
      S.CsqrtM_sq_apply ν x _ (isL2S2_dipole a) hodd_dip Ω,
      S.Ccoll_dipole ν x a Ω]
    change (1 / S.βtr ν x) * (S.βtr ν x * inner ℝ (Ω : E3) a) = inner ℝ (Ω : E3) a
    field_simp [hβ.ne']
  · have hsq_fun : (fun Ω : S2 => (v Ω) ^ 2) =
        fun Ω => (1 / S.βtr ν x) ^ 2 *
          (S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) a) Ω *
           S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) a) Ω) := by
      funext Ω; dsimp only [v]; ring
    rw [hsq_fun, integral_const_mul,
      S.CsqrtM_sq ν x _ _ (isL2S2_dipole a) (isL2S2_dipole a) hodd_dip hodd_dip]
    have hdip_int : Integrable (fun Ω : S2 => (inner ℝ (Ω : E3) a) ^ 2) sphereSurf := by
      let : IsFiniteMeasure sphereSurf := sphere_finite_thm1
      have hc : Continuous (fun Ω : S2 => (inner ℝ (Ω : E3) a) ^ 2) :=
        (continuous_subtype_val.inner continuous_const).pow 2
      refine Integrable.of_bound hc.aestronglyMeasurable (‖a‖ ^ 2) (ae_of_all _ ?_)
      intro Ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |inner ℝ (Ω : E3) a| ≤ ‖a‖ := by
        calc |inner ℝ (Ω : E3) a| = ‖inner ℝ (Ω : E3) a‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(Ω : E3)‖ * ‖a‖ := norm_inner_le_norm _ _
          _ = ‖a‖ := by rw [mem_sphere_zero_iff_norm.mp Ω.2, one_mul]
      nlinarith [sq_abs (inner ℝ (Ω : E3) a), abs_nonneg (inner ℝ (Ω : E3) a), norm_nonneg a]
    have hcomb :
        S.κ ν x * (∫ Ω : S2, inner ℝ (Ω : E3) a * inner ℝ (Ω : E3) a ∂sphereSurf) +
        S.σs ν x * (∫ Ω : S2, inner ℝ (Ω : E3) a *
          (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
            ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf) ∂sphereSurf) =
        S.βtr ν x * (∫ Ω : S2, (inner ℝ (Ω : E3) a) ^ 2 ∂sphereSurf) := by
      have h1 : (fun Ω : S2 => inner ℝ (Ω : E3) a * inner ℝ (Ω : E3) a) =
          fun Ω : S2 => (inner ℝ (Ω : E3) a) ^ 2 := by funext Ω; ring
      have h2 : ∀ Ω : S2, S.σs ν x * (inner ℝ (Ω : E3) a *
            (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
              ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf)) =
          (S.βtr ν x - S.κ ν x) * (inner ℝ (Ω : E3) a) ^ 2 := by
        intro Ω
        have hd := S.Ccoll_dipole ν x a Ω
        change S.κ ν x * inner ℝ (Ω : E3) a +
          S.σs ν x * (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
            ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf) =
          S.βtr ν x * inner ℝ (Ω : E3) a at hd
        have hs : S.σs ν x * (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
            ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf) =
          (S.βtr ν x - S.κ ν x) * inner ℝ (Ω : E3) a := by linarith
        calc _ = inner ℝ (Ω : E3) a * (S.σs ν x * (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
              ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf)) := by ring
          _ = inner ℝ (Ω : E3) a * ((S.βtr ν x - S.κ ν x) * inner ℝ (Ω : E3) a) := by rw [hs]
          _ = _ := by ring
      rw [h1, ← integral_const_mul (S.σs ν x)]
      have h2' : (fun Ω : S2 => S.σs ν x * (inner ℝ (Ω : E3) a *
            (inner ℝ (Ω : E3) a - (1 / (4 * Real.pi)) *
              ∫ Ω' : S2, S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * inner ℝ (Ω' : E3) a ∂sphereSurf))) =
          fun Ω : S2 => (S.βtr ν x - S.κ ν x) * (inner ℝ (Ω : E3) a) ^ 2 := funext h2
      rw [h2', integral_const_mul]
      ring
    rw [hcomb, integral_sphere_dipole_sq a]
    field_simp [hβ.ne']

/-- **Theorem 1(a) (`thm:bridge`, eq. `eq:thm1a`): Universal 3D sandwich.**
For any `CoupledLinearSystem` with weak solution `(θ, u)`, cross-term integrability `hprimal_int`,
and bounded-below `G_cond` and `G_{rad,eq}`:
1. Universal 3D super-additivity `G_cond + G_{rad,eq} ≤ G_coupled` (holds including transparent
   voids `β_{tr} = 0`), with equality implying simultaneous attainment of `G_cond` and `G_{rad,eq}`.
2. Under positive transport extinction `β_{tr,ν} > 0` on `Ω`, nonemptiness of the Rosseland trial
   set, and the LTE dipole/Tonelli integrability hypotheses `hlte_int`, `G_coupled ≤ G^{3D}_{Rosseland}`. -/
theorem thm1a_universal_3d_sandwich {Freq Bdry : Type*} [MeasurableSpace Freq] [MeasurableSpace Bdry]
    (S : CoupledLinearSystem Freq Bdry)
    (θ : H1Field Bdry) (u : Freq → WField Bdry) (hsol : S.WeakSolution θ u)
    (hprimal_int : ∀ (θt : H1Field Bdry) (ut : Freq → WField Bdry) (vt : Freq → E3 → S2 → ℝ),
      S.PrimalAdmissible θt ut vt →
      let η := H1Field.sub θt θ
      let uP := fun ν => (u ν).evenPart
      let uM := fun ν => (u ν).oddPart
      let h := fun ν => WField.sub (ut ν) (uP ν)
      let vSol := fun ν x Ω => -S.CsqrtM ν x ((uM ν).val x) Ω
      (∀ ν, ∀ x ∈ S.Ω,
        Integrable (fun Ω : S2 => vt ν x Ω * vSol ν x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (ut ν).val x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (uM ν).val x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (ut ν).val x Ω * (uP ν).val x Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => S.Pscat ν x ((ut ν).val x) Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (ut ν).val x Ω * S.Pscat ν x ((uP ν).val x) Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (uP ν).val x Ω * S.Pscat ν x ((ut ν).val x) Ω) sphereSurf ∧
        Integrable (fun Ω : S2 => (h ν).stream x Ω * (uM ν).val x Ω) sphereSurf) ∧
      (∀ ν,
        Integrable (fun x => ∫ Ω : S2, (h ν).stream x Ω * (uM ν).val x Ω ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => S.σs ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((uP ν).val x Ω - S.Pscat ν x ((uP ν).val x) Ω) ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => S.κ ν x * ∫ Ω : S2,
          (h ν).val x Ω * ((uP ν).val x Ω - θ.val x) ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun x => S.κ ν x * ∫ Ω : S2,
          η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf)
          (volume.restrict S.Ω) ∧
        Integrable (fun b => 2 * Real.pi * (S.εw ν b / (2 - S.εw ν b)) *
          (lambertAvg (S.normal b) ((uP ν).tr b) - S.θw b) *
          lambertAvg (S.normal b) ((h ν).tr b)) (S.μB.restrict S.ΓD) ∧
        Integrable (fun b => 2 * ∫ Ω in hemiPlus (S.normal b),
          inner ℝ (Ω : E3) (S.normal b : E3) *
          lambertFluct (S.normal b) ((uP ν).tr b) Ω *
          lambertFluct (S.normal b) ((h ν).tr b) Ω ∂sphereSurf)
          (S.μB.restrict (S.ΓD ∪ S.Γ0diff))) ∧
      Integrable (fun ν => S.w ν * ∫ x in S.Ω, S.κ ν x *
        ∫ Ω : S2, η.val x * (θ.val x - (uP ν).val x Ω) ∂sphereSurf) S.μF)
    (hcond_bdd : BddBelow {val : ℝ | ∃ θt : H1Field Bdry, S.IsH1bc θt ∧ val = S.Econd θt})
    (hrad_bdd : BddBelow {val : ℝ | ∃ (θt : H1Field Bdry) (ut : Freq → WField Bdry)
      (vt : Freq → E3 → S2 → ℝ), S.PrimalAdmissible θt ut vt ∧ val = S.EradCoup θt ut vt}) :
    S.Gcond + S.GradEq ≤ S.Gcoupled θ u ∧
    ((∀ ν, ∀ x ∈ S.Ω, 0 < S.βtr ν x) →
      ({val : ℝ | ∃ θt : H1Field Bdry, S.IsH1bc θt ∧
        Integrable (fun x => matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2)
          (volume.restrict S.Ω) ∧
        val = ∫ x in S.Ω, (matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2)}).Nonempty →
      (∀ θt : H1Field Bdry, S.IsH1bc θt →
        Integrable (fun x => matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2)
          (volume.restrict S.Ω) →
        (∀ ν, Integrable (fun x => (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2) (volume.restrict S.Ω)) ∧
        (∀ ν x, Integrable (fun Ω : S2 => ((1 / S.βtr ν x) *
          S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) (θt.grad x)) Ω) ^ 2) sphereSurf) ∧
        (∀ ν x Ω, Integrable (fun Ω' : S2 => S.Φ ν x (inner ℝ (Ω : E3) (Ω' : E3)) * θt.val x) sphereSurf) ∧
        Integrable (fun ν => S.w ν * ∫ x in S.Ω, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2) S.μF ∧
        (∫ ν, (S.w ν * ∫ x in S.Ω, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2) ∂S.μF) =
        ∫ x in S.Ω, S.kR x * ‖θt.grad x‖ ^ 2) →
      S.Gcoupled θ u ≤ S.GRosseland) ∧
    (S.Gcoupled θ u = S.Gcond + S.GradEq →
      S.Econd θ = S.Gcond ∧
      S.EradCoup θ (fun ν => (u ν).evenPart)
        (fun ν x Ω => -S.CsqrtM ν x ((u ν).oddPart.val x) Ω) = S.GradEq) := by
  have hprimal := master_lemma_primal S θ u hsol hprimal_int
  have hc : S.Gcond ≤ S.Econd θ :=
    csInf_le hcond_bdd ⟨θ, hsol.hθ, rfl⟩
  have hr : S.GradEq ≤
      S.EradCoup θ (fun ν => (u ν).evenPart)
        (fun ν x Ω => -S.CsqrtM ν x ((u ν).oddPart.val x) Ω) :=
    csInf_le hrad_bdd ⟨θ, _, _, hsol.primal_adm, rfl⟩
  have he := hprimal.1
  unfold CoupledLinearSystem.JP at he
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact add_le_add hc hr
  · intro hβtr_pos hross_nonempty hlte_int
    apply le_csInf hross_nonempty
    rintro _ ⟨θt, hθt, hint, rfl⟩
    obtain ⟨hv_int, hang_v, hscat_ang, hfreq_int, hfubini_ross⟩ := hlte_int θt hθt hint
    let vt : Freq → E3 → S2 → ℝ := fun ν x Ω =>
      (1 / S.βtr ν x) * S.CsqrtM ν x (fun ω => inner ℝ (ω : E3) (θt.grad x)) Ω
    have hv_eq : ∀ ν, ∀ x ∈ S.Ω,
        (∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) =
        (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2 := by
      intro ν x hx
      exact (dipole_csqrtM_energy S ν x (θt.grad x) (hβtr_pos ν x hx)).2.2
    have hv_int_eq : ∀ ν,
        (∫ x in S.Ω, ∫ Ω : S2, (vt ν x Ω) ^ 2 ∂sphereSurf) =
        ∫ x in S.Ω, (4 * Real.pi / (3 * S.βtr ν x)) * ‖θt.grad x‖ ^ 2 := by
      intro ν
      exact setIntegral_congr_fun S.measurableSet_Ω (fun x hx => hv_eq ν x hx)
    have hadm : S.PrimalAdmissible θt (fun _ => θt.toWField) vt := {
      hθ := hθt
      hu := fun _ => S.IsW_liftH1 θt (Or.inl hθt)
      heven := fun _ _ _ => rfl
      heven_tr := fun _ _ _ => rfl
      hodd_stream := fun _ x Ω => by
        change inner ℝ (-(Ω : E3)) (θt.grad x) = -inner ℝ (Ω : E3) (θt.grad x)
        rw [inner_neg_left]
      hspec := fun _ _ _ _ => rfl
      hv_odd := fun ν x Ω => by
        dsimp only [vt]
        rw [S.CsqrtM_odd ν x _ (isL2S2_dipole (θt.grad x)) (fun ω => by
          change inner ℝ (-(ω : E3)) (θt.grad x) = -inner ℝ (ω : E3) (θt.grad x)
          rw [inner_neg_left]) Ω]
        ring
      hv_void := fun ν x hx Ω hβ0 => by
        dsimp only [vt]
        rw [S.CsqrtM_zero_void ν x _ Ω hβ0, mul_zero]
      hsqrt := fun ν x hx Ω =>
        (dipole_csqrtM_energy S ν x (θt.grad x) (hβtr_pos ν x hx)).2.1 Ω
      hint_cond := S.H1bc_int θt hθt
      hint_freq := by
        refine hfreq_int.congr (ae_of_all _ fun ν => ?_)
        dsimp only
        rw [lte_freq_eq S θt hθt (vt ν) ν, hv_int_eq ν]
      hint_v := fun ν =>
        (hv_int ν).congr (ae_restrict_of_forall_mem S.measurableSet_Ω (fun x hx => (hv_eq ν x hx).symm))
      hint_scat := fun ν => by
        simp only [H1Field.toWField, CoupledLinearSystem.Pscat, S.Pscat_const, sub_self, mul_zero,
          integral_zero]
        exact integrable_zero _ _ _
      hint_abs := fun ν => by
        simp only [H1Field.toWField, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero,
          mul_zero]
        exact integrable_zero _ _ _
      hint_ang := fun ν x => by
        let : IsFiniteMeasure sphereSurf := sphere_finite_thm1
        exact ⟨hang_v ν x, by simpa [H1Field.toWField] using integrable_const (θt.val x ^ 2)⟩
      hL2_u := fun _ x => isL2S2_const (θt.val x)
      hL2_v := fun ν x => isL2S2_smul (1 / S.βtr ν x) (S.CsqrtM_L2 ν x _ (isL2S2_dipole (θt.grad x)))
      hint_scat_ang := fun ν x => by
        refine ⟨?_, fun Ω => hscat_ang ν x Ω⟩
        simp only [H1Field.toWField, CoupledLinearSystem.Pscat, S.Pscat_const, sub_self, mul_zero]
        exact integrable_zero _ _ _
      hint_hemi := fun ν b _ => by
        let : IsFiniteMeasure sphereSurf := sphere_finite_thm1
        have hc : Continuous (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * θt.tr b) :=
          (continuous_subtype_val.inner continuous_const).mul continuous_const
        have hi : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (S.normal b : E3) * θt.tr b) sphereSurf := by
          refine Integrable.of_bound hc.aestronglyMeasurable |θt.tr b| (ae_of_all _ ?_)
          intro Ω
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |inner ℝ (Ω : E3) (S.normal b : E3)| ≤ 1 := by
            calc |inner ℝ (Ω : E3) (S.normal b : E3)| = ‖inner ℝ (Ω : E3) (S.normal b : E3)‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ‖(Ω : E3)‖ * ‖(S.normal b : E3)‖ := norm_inner_le_norm _ _
              _ = 1 := by
                rw [mem_sphere_zero_iff_norm.mp Ω.2,
                  mem_sphere_zero_iff_norm.mp (S.normal b).2, one_mul]
          nlinarith [abs_nonneg (θt.tr b)]
        refine ⟨hi.restrict, ?_⟩
        simp only [H1Field.toWField, lambertFluct, lambertAvg_const, sub_self,
          zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
        exact integrable_zero _ _ _
      hint_wall := fun ν => by
        have hmD : MeasurableSet S.ΓD := S.measurableSet_ΓH.union S.measurableSet_ΓC
        refine ⟨?_, ?_⟩
        · refine (integrable_zero _ _ _).congr
            (ae_restrict_of_forall_mem hmD fun b hb => ?_)
          simp [H1Field.toWField, lambertAvg_const, S.H1bc_tr θt hθt b hb]
        · simp only [H1Field.toWField, lambertFluct, lambertAvg_const, sub_self,
            zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, integral_zero]
          exact integrable_zero _ _ _
    }
    have hir : Integrable (fun x => S.kR x * ‖θt.grad x‖ ^ 2)
        (volume.restrict S.Ω) := by
      refine (hint.sub hadm.hint_cond).congr ?_
      filter_upwards with x
      change (matQuad (S.kc x) (θt.grad x) + S.kR x * ‖θt.grad x‖ ^ 2) -
        matQuad (S.kc x) (θt.grad x) = S.kR x * ‖θt.grad x‖ ^ 2
      ring
    have her : S.EradCoup θt (fun _ => θt.toWField) vt =
        ∫ x in S.Ω, S.kR x * ‖θt.grad x‖ ^ 2 := by
      rw [← hfubini_ross]
      unfold CoupledLinearSystem.EradCoup
      apply integral_congr_ae
      filter_upwards with ν
      rw [lte_freq_eq S θt hθt (vt ν) ν, hv_int_eq ν]
    calc
      S.Gcoupled θ u ≤ S.JP θt (fun _ => θt.toWField) vt :=
        hprimal.2.1 θt _ vt hadm
      _ = _ := by
        rw [CoupledLinearSystem.JP, her, CoupledLinearSystem.Econd,
          integral_add hadm.hint_cond hir]
  · intro heq
    constructor <;> linarith only [hc, hr, he, heq]

private lemma sinh_pos_aux {x : ℝ} (hx : 0 < x) :
    0 < Real.sinh x := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

private lemma zCoth_pos_aux {z : ℝ} (hz : 0 ≤ z) :
    0 < zCoth z := by
  rcases hz.eq_or_lt with h | h
  · simp [zCoth, ← h]
  · rw [zCoth, if_neg h.ne']
    exact div_pos (mul_pos h (Real.cosh_pos _)) (sinh_pos_aux h)

private lemma Kfunc_le_sum_aux {c r L γ h : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hL : 0 < L)
    (hγ : 0 ≤ γ) (hh : 0 ≤ h) :
    Kfunc c r L γ h ≤ c + r := by
  have hz : 0 < zCoth (γ * L / 2) := zCoth_pos_aux (by positivity)
  unfold Kfunc
  apply div_le_self (by positivity)
  exact le_add_of_nonneg_right (by positivity)

private lemma profile_integral
    {L γ : ℝ} {d p : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt d (p x) x)
    (hp : ∀ x, HasDerivAt p (γ ^ 2 * d x) x)
    (A B : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f x = A + B * ((p x) ^ 2 + γ ^ 2 * (d x) ^ 2)) :
    (∫ x in (0 : ℝ)..L, f x) =
      A * L + B * (d L * p L - d 0 * p 0) := by
  have hdc : Continuous d :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hpc : Continuous p :=
    continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hc : Continuous f := by
    rw [funext hf]
    fun_prop
  have hF : ∀ x, HasDerivAt
      (fun y => A * y + B * (d y * p y)) (f x) x := by
    intro x
    rw [hf x]
    convert ((hasDerivAt_id' x).const_mul A).add
      (((hd x).mul (hp x)).const_mul B) using 1 <;> ring
  calc
    (∫ x in (0 : ℝ)..L, f x) =
        (A * L + B * (d L * p L)) -
          (A * 0 + B * (d 0 * p 0)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hF x) (hc.intervalIntegrable _ _)
    _ = _ := by ring

private lemma sinh_profile {L γ : ℝ}
    (hL : 0 < L) (hγ : 0 ≤ γ) (a : ℝ) :
    ∃ d p : ℝ → ℝ,
      (∀ x, HasDerivAt d (p x) x) ∧
      (∀ x, HasDerivAt p (γ ^ 2 * d x) x) ∧
      d 0 = a ∧ d L = -a ∧
      p 0 = -(2 * zCoth (γ * L / 2) / L) * a ∧
      p L = p 0 := by
  rcases hγ.eq_or_lt with hzero | hpos
  · subst γ
    refine ⟨fun x => a * (1 - 2 * x / L), fun _ => -(2 / L) * a,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      convert ((((hasDerivAt_id' x).const_mul 2).div_const L).const_sub
        1).const_mul a using 1 <;> ring
    · intro x
      simpa using (hasDerivAt_const x (-(2 / L) * a))
    · simp
    · field_simp <;> ring
    · simp [zCoth]
    · rfl
  · let z := γ * L / 2
    have hz : 0 < z := by
      dsimp [z]
      positivity
    have hs : 0 < Real.sinh z := sinh_pos_aux hz
    let m := a / Real.sinh z
    let y := fun x : ℝ => γ * (L / 2 - x)
    let d := fun x : ℝ => m * Real.sinh (y x)
    let p := fun x : ℝ => m * (-γ) * Real.cosh (y x)
    have hy : ∀ x, HasDerivAt y (-γ) x := by
      intro x
      dsimp [y]
      convert ((hasDerivAt_id' x).const_sub (L / 2)).const_mul γ
        using 1 <;> ring
    have hy0 : y 0 = z := by dsimp [y, z]; ring
    have hyL : y L = -z := by dsimp [y, z]; ring
    refine ⟨d, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp only [d, p]
      convert ((Real.hasDerivAt_sinh (y x)).comp x (hy x)).const_mul m
        using 1 <;> (first | rfl | ring)
    · intro x
      dsimp only [d, p]
      convert ((Real.hasDerivAt_cosh (y x)).comp x (hy x)).const_mul
        (m * (-γ)) using 1 <;> (first | rfl | ring)
    · simp only [d, hy0, m]
      field_simp
    · simp only [d, hyL, Real.sinh_neg, m]
      field_simp <;> ring
    · change m * (-γ) * Real.cosh (y 0) = -(2 * zCoth z / L) * a
      rw [hy0, zCoth, if_neg hz.ne']
      dsimp only [m]
      have hz' : 2 * z = γ * L := by dsimp [z]; ring
      field_simp
      linear_combination -a * Real.cosh z * hz'
    · simp only [p, hyL, hy0, Real.cosh_neg]

private lemma cosh_profile {L γ : ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (a : ℝ) :
    ∃ d p : ℝ → ℝ,
      (∀ x, HasDerivAt d (p x) x) ∧
      (∀ x, HasDerivAt p (γ ^ 2 * d x) x) ∧
      d 0 = a ∧ d L = a ∧
      p 0 = -(γ ^ 2 * L / (2 * zCoth (γ * L / 2))) * a ∧
      p L = -p 0 := by
  let z := γ * L / 2
  have hz : 0 < z := by
    dsimp [z]
    positivity
  have hs : 0 < Real.sinh z := sinh_pos_aux hz
  have hc : 0 < Real.cosh z := Real.cosh_pos _
  let m := a / Real.cosh z
  let y := fun x : ℝ => γ * (L / 2 - x)
  let d := fun x : ℝ => m * Real.cosh (y x)
  let p := fun x : ℝ => m * (-γ) * Real.sinh (y x)
  have hy : ∀ x, HasDerivAt y (-γ) x := by
    intro x
    dsimp [y]
    convert ((hasDerivAt_id' x).const_sub (L / 2)).const_mul γ
      using 1 <;> ring
  have hy0 : y 0 = z := by dsimp [y, z]; ring
  have hyL : y L = -z := by dsimp [y, z]; ring
  refine ⟨d, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [d, p]
    convert ((Real.hasDerivAt_cosh (y x)).comp x (hy x)).const_mul m
      using 1 <;> (first | rfl | ring)
  · intro x
    dsimp only [d, p]
    convert ((Real.hasDerivAt_sinh (y x)).comp x (hy x)).const_mul
      (m * (-γ)) using 1 <;> (first | rfl | ring)
  · simp only [d, hy0, m]
    field_simp
  · simp only [d, hyL, Real.cosh_neg, m]
    field_simp
  · change m * (-γ) * Real.sinh (y 0) =
      -(γ ^ 2 * L / (2 * zCoth z)) * a
    rw [hy0, zCoth, if_neg hz.ne']
    dsimp only [m]
    field_simp
    dsimp only [z]
    ring
  · simp only [p, hyL, hy0, Real.sinh_neg]
    ring

private lemma primal_choice {c r L z h : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hL : 0 < L)
    (hz : 0 < z) (hh : 0 ≤ h) :
    ∃ a : ℝ,
      (c + r) * (1 + 2 * r / (c + r) * a) ^ 2 +
        (4 * (c * r / (c + r)) * z + 2 * h * L) * a ^ 2 =
      (c + r) / (1 + (r / c) / (z + (c + r) * h * L / (2 * c * r))) := by
  let A := z + (c + r) * h * L / (2 * c * r)
  have hA : 0 < A := by dsimp [A]; positivity
  have hcoef :
      4 * (c * r / (c + r)) * z + 2 * h * L =
      4 * (c * r / (c + r)) * A := by
    dsimp [A]
    field_simp <;> ring
  let a := -(c + r) / (2 * (c * A + r))
  refine ⟨a, ?_⟩
  rw [hcoef]
  change (c + r) * (1 + 2 * r / (c + r) * a) ^ 2 +
      4 * (c * r / (c + r)) * A * a ^ 2 =
    (c + r) / (1 + (r / c) / A)
  have hden : 0 < c * A + r := by positivity
  have hden' : 0 < 1 + (r / c) / A := by positivity
  dsimp only [a]
  field_simp <;> ring

private lemma dual_choice {c r L z h e : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hL : 0 < L)
    (hz : 0 < z) (hh : 0 ≤ h) (hzero : e = 0 → h = 0) :
    ∃ a : ℝ,
      (e = 0 → r / (c + r) + a = 0) ∧
      L / (c + r) + L * a ^ 2 / ((c * r / (c + r)) * z) +
        (if e = 0 then 0 else 2 * (r / (c + r) + a) ^ 2 / h) =
      L / (c + r) *
        (1 + (r / c) / (z + (c + r) * h * L / (2 * c * r))) := by
  let A := z + (c + r) * h * L / (2 * c * r)
  let s := c * r / (c + r)
  let t := r / (c + r)
  let a := -(t * z / A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hAz : A - z = h * L / (2 * s) := by
    dsimp [A, s]
    field_simp <;> ring
  have hq : t + a = t * (A - z) / A := by
    dsimp only [a]
    field_simp <;> ring
  have hwall :
      (if e = 0 then 0 else 2 * (t + a) ^ 2 / h) =
      L * t ^ 2 * (A - z) / (s * A ^ 2) := by
    by_cases h0 : h = 0
    · have hdiff : A - z = 0 := by rw [hAz, h0]; simp
      simp [h0, hdiff]
    · rw [if_neg (mt hzero h0), hq, hAz]
      field_simp <;> ring
  refine ⟨a, ?_, ?_⟩
  · intro he
    change t + a = 0
    rw [hq, hAz, hzero he]
    simp
  · change L / (c + r) + L * a ^ 2 / (s * z) +
        (if e = 0 then 0 else 2 * (t + a) ^ 2 / h) =
      L / (c + r) * (1 + (r / c) / A)
    rw [hwall]
    calc
      _ = L / (c + r) + L * t ^ 2 / (s * A) := by
        dsimp only [a]
        field_simp <;> ring
      _ = _ := by
        dsimp only [s, t]
        field_simp <;> ring

private lemma primal_slab_bound {c r L γ α h k : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hL : 0 < L)
    (hγ : 0 ≤ γ) (hh : 0 ≤ h)
    (hα : c * r / (c + r) * γ ^ 2 = α)
    (htest : ∀ (a : ℝ) (v d p : ℝ → ℝ),
      (∀ x, v x = -(1 + 2 * r / (c + r) * a) / L) →
      (∀ x, HasDerivAt d (p x) x) →
      Continuous p → d 0 = a → d L = -a →
      k ≤ L * ((∫ x in (0 : ℝ)..L,
        (c + r) * (v x) ^ 2 + (c * r / (c + r)) * (p x) ^ 2 +
          α * (d x) ^ 2) + h * ((d 0) ^ 2 + (d L) ^ 2))) :
    k ≤ Kfunc c r L γ h := by
  let z := zCoth (γ * L / 2)
  let s := c * r / (c + r)
  have hz : 0 < z := zCoth_pos_aux (by positivity)
  obtain ⟨a, ha⟩ := primal_choice hc hr hL hz hh
  obtain ⟨d, p, hd, hp, hd0, hdL, hp0, hpL⟩ := sinh_profile hL hγ a
  let v := fun _ : ℝ => -(1 + 2 * r / (c + r) * a) / L
  have hpc : Continuous p :=
    continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have ht := htest a v d p (fun _ => rfl) hd hpc hd0 hdL
  have hi :
      (∫ x in (0 : ℝ)..L,
        (c + r) * (v x) ^ 2 + s * (p x) ^ 2 + α * (d x) ^ 2) =
      ((c + r) * (v 0) ^ 2) * L + s * (d L * p L - d 0 * p 0) := by
    apply profile_integral hd hp
    intro x
    change (c + r) * (v 0) ^ 2 + s * (p x) ^ 2 + α * (d x) ^ 2 =
      (c + r) * (v 0) ^ 2 + s * ((p x) ^ 2 + γ ^ 2 * (d x) ^ 2)
    rw [← hα]
    dsimp only [s]
    ring
  change k ≤ L * ((∫ x in (0 : ℝ)..L,
    (c + r) * (v x) ^ 2 + s * (p x) ^ 2 + α * (d x) ^ 2) +
      h * ((d 0) ^ 2 + (d L) ^ 2)) at ht
  rw [hi, hd0, hdL, hpL, hp0] at ht
  apply ht.trans
  apply le_of_eq
  change _ = (c + r) / (1 + (r / c) / (z + (c + r) * h * L / (2 * c * r)))
  rw [← ha]
  dsimp only [v, s, z]
  field_simp <;> ring

private lemma dual_slab_bound {c r L γ h e k : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hL : 0 < L)
    (hγ : 0 < γ) (hh : 0 ≤ h) (hzero : e = 0 → h = 0)
    (htest : ∀ (q p : ℝ → ℝ),
      (∀ x, HasDerivAt q (p x) x) → Continuous p →
      (e = 0 → q 0 = 0 ∧ q L = 0) →
      let D := (∫ x in (0 : ℝ)..L,
        (1 - q x) ^ 2 / c + (q x) ^ 2 / r +
          (p x) ^ 2 / ((c * r / (c + r)) * γ ^ 2)) +
        (if e = 0 then 0 else ((q 0) ^ 2 + (q L) ^ 2) / h)
      0 < D ∧ L / D ≤ k) :
    Kfunc c r L γ h ≤ k := by
  let z := zCoth (γ * L / 2)
  let s := c * r / (c + r)
  let t := r / (c + r)
  have hz : 0 < z := zCoth_pos_aux (by positivity)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨a, ha0, ha⟩ := dual_choice hc hr hL hz hh hzero
  obtain ⟨d, p, hd, hp, hd0, hdL, hp0, hpL⟩ := cosh_profile hL hγ a
  let q := fun x => t + d x
  have hq : ∀ x, HasDerivAt q (p x) x := by
    intro x
    exact (hd x).const_add t
  have hpc : Continuous p :=
    continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hq0 : q 0 = t + a := by simp only [q, hd0]
  have hqL : q L = t + a := by simp only [q, hdL]
  have hbc : e = 0 → q 0 = 0 ∧ q L = 0 := by
    intro he
    rw [hq0, hqL]
    exact ⟨ha0 he, ha0 he⟩
  have ht := (htest q p hq hpc hbc).2
  have hi :
      (∫ x in (0 : ℝ)..L,
        (1 - q x) ^ 2 / c + (q x) ^ 2 / r +
          (p x) ^ 2 / (s * γ ^ 2)) =
      L / (c + r) + L * a ^ 2 / (s * z) := by
    calc
      _ = (1 / (c + r)) * L +
          (1 / (s * γ ^ 2)) * (d L * p L - d 0 * p 0) := by
        apply profile_integral hd hp
        intro x
        dsimp only [q, t, s]
        field_simp <;> ring
      _ = _ := by
        rw [hd0, hdL, hpL, hp0]
        change (1 / (c + r)) * L +
            (1 / (s * γ ^ 2)) *
              (a * (-(-(γ ^ 2 * L / (2 * z)) * a)) -
                a * (-(γ ^ 2 * L / (2 * z)) * a)) =
          L / (c + r) + L * a ^ 2 / (s * z)
        field_simp <;> ring
  change L / ((∫ x in (0 : ℝ)..L,
    (1 - q x) ^ 2 / c + (q x) ^ 2 / r +
      (p x) ^ 2 / (s * γ ^ 2)) +
    (if e = 0 then 0 else ((q 0) ^ 2 + (q L) ^ 2) / h)) ≤ k at ht
  rw [hi, hq0, hqL, ← two_mul] at ht
  change L / (L / (c + r) + L * a ^ 2 / ((c * r / (c + r)) * z) +
    (if e = 0 then 0 else 2 * (r / (c + r) + a) ^ 2 / h)) ≤ k at ht
  rw [ha] at ht
  apply le_trans _ ht
  apply le_of_eq
  let A := z + (c + r) * h * L / (2 * c * r)
  have hA : 0 < A := by dsimp [A]; positivity
  have hden : 0 < 1 + r / c / A := by positivity
  change (c + r) / (1 + r / c / A) =
    L / (L / (c + r) * (1 + r / c / A))
  field_simp <;> ring

private lemma streaming_bound_aux {L c F e τ k : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hF : 0 < F)
    (he : e ∈ Icc (0 : ℝ) 1) (hτ : 0 ≤ τ)
    (htest : ∀ qc qr : ℝ,
      let D := L * qc ^ 2 / c +
        (if e = 0 then (if qr = 0 then 0 else 1)
         else (2 / e - 1 + τ) * qr ^ 2 / F)
      (e = 0 → qr = 0) → 0 < D → L * (qc + qr) ^ 2 / D ≤ k) :
    c ≤ k ∧ (if e = 0 then c else c + F * L / (2 / e - 1 + τ)) ≤ k := by
  have hbase : c ≤ k := by
    have ht := htest 1 0 (fun _ => rfl)
    have hd :
        L * (1 : ℝ) ^ 2 / c +
          (if e = 0 then (if (0 : ℝ) = 0 then (0 : ℝ) else 1)
           else (2 / e - 1 + τ) * (0 : ℝ) ^ 2 / F) = L / c := by
      simp
    rw [hd] at ht
    have h := ht (by positivity)
    convert h using 1
    field_simp <;> ring
  refine ⟨hbase, ?_⟩
  by_cases he0 : e = 0
  · simpa [he0] using hbase
  · rw [if_neg he0]
    have hep : 0 < e := lt_of_le_of_ne he.1 (Ne.symm he0)
    have he2 : 2 ≤ 2 / e := by
      rw [le_div_iff₀ hep]
      linarith [he.2]
    let D := 2 / e - 1 + τ
    have hD : 0 < D := by dsimp [D]; linarith
    let a := c / L
    let b := F / D
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hd :
        L * a ^ 2 / c +
          (if e = 0 then (if b = 0 then 0 else 1)
           else (2 / e - 1 + τ) * b ^ 2 / F) = a + b := by
      rw [if_neg he0]
      change L * a ^ 2 / c + D * b ^ 2 / F = a + b
      dsimp only [a, b]
      field_simp <;> ring
    have ht := htest a b (fun h => (he0 h).elim)
    rw [hd] at ht
    have hk := ht (add_pos ha hb)
    apply le_trans _ hk
    apply le_of_eq
    change c + F * L / D = L * (a + b) ^ 2 / (a + b)
    calc
      _ = L * (a + b) := by
        dsimp only [a, b]
        field_simp <;> ring
      _ = _ := by
        have hab : 0 < a + b := by positivity
        field_simp <;> ring

/-- **Theorem 1(b) (`thm:bridge`, eq. `eq:slab_enclosure`): All-regime two-sided slab enclosure.**
For a homogeneous gray slab of thickness `L > 0` with `k_c > 0`, `κ ≥ 0`, `σ_s ≥ 0`,
`β_{tr} > 0`, `β_2 > 0`, `n > 0`, `σ > 0`, `T_0 > 0`, `ε_w ∈ [0, 1]`, and `τ_S = β_S L ≥ 0`:
1. The actual 1D primal `P_1` bulk integral `∫_0^L (K (s')² + k_* (d')² + α_0 d²) dx + h_w (d(0)² + d(L)²)`
   for the hyperbolic trial `d(x) = d_0 sinh(γ_BL (L/2 - x)) / sinh(γ_BL L/2)` evaluates in
   closed form and minimizes over `d_0 ∈ ℝ` to `K(γ_{BL}, h_w) / L ≤ (k_c + k_R) / L`.
2. For `κ > 0`, the actual 1D dual `P_1` bulk dissipation integral
   `∫_0^L ((1 - q_r)² / k_c + q_r² / k_R + (q_r')² / (k_* γ_dual²)) dx + (2/h_w^{dual}) q_r(0)²`
   for `q_r(x) = r_bulk (1 - c_b cosh(γ_dual (x - L/2)) / cosh(γ_dual L/2))` evaluates in
   closed form and minimizes over `c_b ∈ ℝ` to `L / K(γ_{dual}, h_w^{dual})`.
3. Consequently, any effective conductivity `k_eff` bounded above by the 1D primal `P_1`
   variational integral and below by the 1D dual `P_1` and streaming-kernel integrals satisfies
   `eq:slab_enclosure`. -/
theorem thm1b_slab_enclosure
    {L kc κ σs βtr β2 n σ T0 εw τS keff : ℝ}
    (hL : 0 < L) (hkc : 0 < kc) (hκ : 0 ≤ κ) (_hσs : 0 ≤ σs)
    (hβtr : 0 < βtr) (hβ2 : 0 < β2) (hn : 0 < n) (hσ : 0 < σ) (hT0 : 0 < T0)
    (hεw : εw ∈ Icc (0 : ℝ) 1) (hτS : 0 ≤ τS)
    (hprimal_p1 : ∀ (d0 : ℝ) (s' d d' : ℝ → ℝ),
      let kR := kR_gray n σ T0 βtr
      let K := kc + kR
      let kstar := kc * kR / K
      let α0 := 3 * κ * βtr * kR
      let hw := hwPrimal n σ T0 εw
      (∀ x, s' x = -(1 + 2 * kR / K * d0) / L) →
      (∀ x, HasDerivAt d (d' x) x) →
      Continuous d' → d 0 = d0 → d L = -d0 →
      keff ≤ L * ((∫ x in (0 : ℝ)..L, K * (s' x) ^ 2 + kstar * (d' x) ^ 2 + α0 * (d x) ^ 2) +
        hw * ((d 0) ^ 2 + (d L) ^ 2)))
    (hdual_p1 : 0 < κ → ∀ (qr qr' : ℝ → ℝ),
      let kR := kR_gray n σ T0 βtr
      let K := kc + kR
      let kstar := kc * kR / K
      let γd := gammaDual kc kR κ βtr β2
      let hwd := hwDual n σ T0 εw
      (∀ x, HasDerivAt qr (qr' x) x) → Continuous qr' →
      (εw = 0 → qr 0 = 0 ∧ qr L = 0) →
      let Dval := (∫ x in (0 : ℝ)..L, (1 - qr x) ^ 2 / kc + (qr x) ^ 2 / kR +
        (qr' x) ^ 2 / (kstar * γd ^ 2)) +
        (if εw = 0 then 0 else ((qr 0) ^ 2 + (qr L) ^ 2) / hwd)
      0 < Dval ∧ L / Dval ≤ keff)
    (hdual_stream : ∀ qc qr : ℝ,
      let Dval := L * qc ^ 2 / kc +
        (if εw = 0 then (if qr = 0 then 0 else 1)
         else (2 / εw - 1 + τS) * qr ^ 2 / (4 * n ^ 2 * σ * T0 ^ 3))
      (εw = 0 → qr = 0) → 0 < Dval → L * (qc + qr) ^ 2 / Dval ≤ keff) :
    let kR := kR_gray n σ T0 βtr
    let γBL := gammaBL kc kR κ βtr
    let γD := gammaDual kc kR κ βtr β2
    let hw := hwPrimal n σ T0 εw
    let hwd := hwDual n σ T0 εw
    max (if 0 < κ then Kfunc kc kR L γD hwd else 0)
        (streamingLower kc n σ T0 L εw τS) ≤ keff ∧
    keff ≤ Kfunc kc kR L γBL hw ∧
    Kfunc kc kR L γBL hw ≤ kc + kR := by
  let r := kR_gray n σ T0 βtr
  let γ := gammaBL kc r κ βtr
  let γd := gammaDual kc r κ βtr β2
  let h := hwPrimal n σ T0 εw
  let hd := hwDual n σ T0 εw
  have hr : 0 < r := by unfold r kR_gray; positivity
  have hγ : 0 ≤ γ := Real.sqrt_nonneg _
  have he : 0 ≤ εw := hεw.1
  have he2 : 0 < 2 - εw := by linarith [hεw.2]
  have hh : 0 ≤ h := by unfold h hwPrimal; positivity
  have hhd : 0 ≤ hd := by
    unfold hd hwDual
    split
    · exact le_rfl
    · positivity
  have hhd0 : εw = 0 → hd = 0 := by
    intro he0
    simp [hd, hwDual, he0]
  have hα : kc * r / (kc + r) * γ ^ 2 = 3 * κ * βtr * r := by
    unfold γ gammaBL
    rw [Real.sq_sqrt (by positivity)]
    field_simp <;> ring
  have hs := streaming_bound_aux hL hkc
    (show 0 < 4 * n ^ 2 * σ * T0 ^ 3 by positivity) hεw hτS hdual_stream
  change max (if 0 < κ then Kfunc kc r L γd hd else 0)
      (streamingLower kc n σ T0 L εw τS) ≤ keff ∧
    keff ≤ Kfunc kc r L γ h ∧ Kfunc kc r L γ h ≤ kc + r
  refine ⟨max_le ?_ hs.2, ?_, Kfunc_le_sum_aux hkc hr hL hγ hh⟩
  · by_cases hk : 0 < κ
    · rw [if_pos hk]
      have hγd : 0 < γd := by
        unfold γd gammaDual gammaBL
        positivity
      exact dual_slab_bound hkc hr hL hγd hhd hhd0 (hdual_p1 hk)
    · rw [if_neg hk]
      exact hkc.le.trans hs.1
  · exact primal_slab_bound hkc hr hL hγ hh hα hprimal_p1

private lemma mirror_Kfunc (c r L γ : ℝ) :
    Kfunc c r L γ 0 =
      (c + r) / (1 + (r / c) * tanhDiv (γ * L / 2)) := by
  have hz : ∀ z : ℝ, (zCoth z)⁻¹ = tanhDiv z := by
    intro z
    by_cases h : z = 0
    · simp [h, zCoth, tanhDiv]
    · rw [zCoth, tanhDiv, if_neg h, if_neg h,
        Real.tanh_eq_sinh_div_cosh]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
  unfold Kfunc
  simp only [mul_zero, zero_mul, zero_div, add_zero]
  rw [div_eq_mul_inv (r / c), hz]

private lemma mirror_zero_aux {c r L : ℝ}
    (hc : 0 < c) (hr : 0 < r) :
    Kfunc c r L 0 0 = c := by
  rw [mirror_Kfunc]
  simp only [zero_mul, zero_div, tanhDiv, if_true, mul_one]
  have hden : 0 < 1 + r / c := by positivity
  field_simp <;> ring

private lemma tanhDiv_limit_aux :
    Tendsto tanhDiv (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hs : Tendsto (fun z : ℝ => Real.sinh z / z)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sinh 0))
  have hc : Tendsto Real.cosh (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hc' := (Real.continuous_cosh.tendsto (0 : ℝ)).mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using hc'
  have h := hs.div hc one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  change Real.sinh z / z / Real.cosh z = tanhDiv z
  rw [tanhDiv, if_neg hz', Real.tanh_eq_sinh_div_cosh]
  simp only [div_eq_mul_inv]
  ring

private lemma tanhDiv_bounds_aux {z : ℝ} (hz : 0 < z) :
    0 ≤ tanhDiv z ∧ tanhDiv z ≤ 1 / z := by
  rw [tanhDiv, if_neg hz.ne', Real.tanh_eq_sinh_div_cosh]
  have hs := sinh_pos_aux hz
  have hc := Real.cosh_pos z
  have hsc : Real.sinh z ≤ Real.cosh z := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-z)]
  constructor
  · positivity
  · exact div_le_div_of_nonneg_right
      ((div_le_iff₀ hc).mpr (by simpa using hsc)) hz.le

private lemma mirror_width_atTop {r κ b b₂ L : ℝ}
    (hr : 0 < r) (hk : 0 < κ) (hb : 0 < b)
    (hb₂ : 0 < b₂) (hL : 0 < L) :
    Tendsto (fun c : ℝ => gammaDual c r κ b b₂ * L / 2)
      (𝓝[>] 0) atTop := by
  let A := 3 * κ * b
  let B := Real.sqrt (1 + 4 * κ / (5 * b₂))
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hid : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_atTop.2 ?_
  intro M
  let T := M * 2 / L * B
  have ht : Tendsto (fun c : ℝ => T ^ 2 * c)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := T ^ 2)).mul hid
  have he : ∀ᶠ c : ℝ in 𝓝[>] 0, T ^ 2 * c < A * r :=
    ht.eventually (gt_mem_nhds (mul_pos hA hr))
  filter_upwards [self_mem_nhdsWithin, he] with c hc hct
  have hcp : 0 < c := hc
  have hsq : T ^ 2 ≤ A * (1 + r / c) := by
    rw [← mul_le_mul_iff_left₀ hcp]
    calc
      T ^ 2 * c ≤ A * r := hct.le
      _ ≤ A * (1 + r / c) * c := by
        have haux : A * (1 + r / c) * c = A * c + A * r := by
          field_simp <;> ring
        rw [haux]
        exact le_add_of_nonneg_left (mul_nonneg hA.le hcp.le)
  have hsqrt : T ≤ Real.sqrt (A * (1 + r / c)) := by
    have hnon : 0 ≤ A * (1 + r / c) := by positivity
    have hs := Real.sq_sqrt hnon
    have hp := Real.sqrt_nonneg (A * (1 + r / c))
    nlinarith
  change M ≤ Real.sqrt (A * (1 + r / c)) / B * L / 2
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
    ← div_le_iff₀ hL, le_div_iff₀ hB]
  exact hsqrt

private lemma mirror_large_ratio {r κ b b₂ L : ℝ}
    (hr : 0 < r) (hk : 0 < κ) (hb : 0 < b)
    (hb₂ : 0 < b₂) (hL : 0 < L)
    (f : ℝ → ℝ)
    (hlower : ∀ c : ℝ, 0 < c →
      (c + r) / (1 + (r / c) *
        tanhDiv (gammaDual c r κ b b₂ * L / 2)) ≤ f c) :
    Tendsto (fun c : ℝ => f c / c) (𝓝[>] 0) atTop := by
  let z := fun c : ℝ => gammaDual c r κ b b₂ * L / 2
  have hz : Tendsto z (𝓝[>] 0) atTop :=
    mirror_width_atTop hr hk hb hb₂ hL
  have hid : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi : Tendsto (fun c => 1 / z c) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hz
  have hsmall : Tendsto (fun c : ℝ => c / r + 1 / z c)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.div_const r).add hi
  refine tendsto_atTop.2 ?_
  intro M
  let N := max M 0
  have hN : 0 ≤ N := le_max_right _ _
  have hlim : Tendsto (fun c : ℝ => N * (c / r + 1 / z c))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := N)).mul hsmall
  have he : ∀ᶠ c : ℝ in 𝓝[>] 0, N * (c / r + 1 / z c) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, he] with c hc hec
  have hcp : 0 < c := hc
  have hzp : 0 < z c := by
    dsimp [z, gammaDual, gammaBL]
    positivity
  obtain ⟨ht0, ht1⟩ := tanhDiv_bounds_aux hzp
  have hd : 0 < 1 + (r / c) * tanhDiv (z c) := by positivity
  calc
    M ≤ N := le_max_left _ _
    _ ≤ ((c + r) / (1 + (r / c) * tanhDiv (z c))) / c := by
      rw [le_div_iff₀ hcp, le_div_iff₀ hd]
      calc
        N * c * (1 + r / c * tanhDiv (z c)) =
            N * (c / r + tanhDiv (z c)) * r := by
          field_simp <;> ring
        _ ≤ N * (c / r + 1 / z c) * r := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (add_le_add_right ht1 _) hN) hr.le
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right hec.le hr.le
        _ ≤ c + r := by linarith
    _ ≤ f c / c := div_le_div_of_nonneg_right (hlower c hcp) hcp.le

private lemma mirror_small_absorption
    {L n σ T0 β g c : ℝ}
    (hL : 0 < L) (hn : 0 < n) (hσ : 0 < σ) (hT0 : 0 < T0)
    (hβ : 0 < β) (hg : g < 1) (hc : 0 < c)
    (f : ℝ → ℝ)
    (hbounds : ∀ x : ℝ, 0 < x → x ≤ β →
      let b := x + (1 - g) * (β - x)
      let r := kR_gray n σ T0 b
      c ≤ f x ∧
      f x ≤ (c + r) / (1 + (r / c) * tanhDiv (gammaBL c r x b * L / 2))) :
    Tendsto (fun x => f x / c) (𝓝[>] 0) (𝓝 1) := by
  let b := fun x : ℝ => x + (1 - g) * (β - x)
  let r := fun x : ℝ => kR_gray n σ T0 (b x)
  let z := fun x : ℝ => gammaBL c (r x) x (b x) * L / 2
  have hg' : 0 < 1 - g := sub_pos.mpr hg
  have hb0 : 0 < b 0 := by
    dsimp [b]
    simpa using mul_pos hg' hβ
  have hr0 : 0 < r 0 := by
    dsimp only [r, kR_gray]
    positivity
  have hbc : Continuous b := by
    dsimp [b]
    fun_prop
  have hrc : ContinuousAt r 0 := by
    unfold r kR_gray
    exact continuousAt_const.div
      (continuousAt_const.mul hbc.continuousAt) (by positivity)
  have hzc : ContinuousAt z 0 := by
    unfold z gammaBL
    fun_prop (disch := positivity)
  have hz0 : z 0 = 0 := by simp [z, gammaBL]
  have hzt : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
      hzc.continuousWithinAt
    rwa [hz0] at ht
  have hrt : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) :=
    hrc.continuousWithinAt
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ β := by
    have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < β :=
      (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hβ)
    filter_upwards [self_mem_nhdsWithin, hlt] with x hx hxβ
    exact ⟨hx, hxβ.le⟩
  have hzne : Tendsto z (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hzt, ?_⟩
    filter_upwards [he] with x hx
    have hx0 := hx.1
    have hxb : 0 ≤ β - x := sub_nonneg.mpr hx.2
    have hbx : 0 < b x := by dsimp [b]; positivity
    have hrx : 0 < r x := by dsimp only [r, kR_gray]; positivity
    have hzx : 0 < z x := by dsimp only [z, gammaBL]; positivity
    exact hzx.ne'
  have ht : Tendsto (fun x => tanhDiv (z x)) (𝓝[>] 0) (𝓝 1) :=
    tanhDiv_limit_aux.comp hzne
  have hden : 0 < 1 + r 0 / c * 1 := by positivity
  have hu : Tendsto
      (fun x => ((c + r x) / (1 + (r x / c) * tanhDiv (z x))) / c)
      (𝓝[>] 0) (𝓝 (((c + r 0) / (1 + (r 0 / c) * 1)) / c)) :=
    (((tendsto_const_nhds (x := c)).add hrt).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((hrt.div_const c).mul ht)) hden.ne').div_const c
  have heq : ((c + r 0) / (1 + (r 0 / c) * 1)) / c = 1 := by
    field_simp <;> ring
  rw [heq] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · filter_upwards [he] with x hx
    exact (one_le_div hc).mpr (hbounds x hx.1 hx.2).1
  · filter_upwards [he] with x hx
    exact div_le_div_of_nonneg_right (hbounds x hx.1 hx.2).2 hc.le

/-- **Theorem 1(b) mirror collapse and noncommuting limits (`thm:bridge`, eqs. `eq:mirror_collapse`,
`eq:noncommuting_limits`).**
At mirror walls `ε_w = 0` with fixed `L, T_0, n, σ, β > 0` and `g_1, g_2 < 1`:
1. At `κ = 0`, the enclosure collapses identically to `k_eff = k_c`.
2. For `κ > 0`, `eq:mirror_collapse` holds.
3. For any family `k_eff(k_c, κ)` satisfying the mirror enclosure `eq:mirror_collapse`,
   the iterated limits do not commute:
   - `∀ k_c > 0`, `Tendsto (fun κ => k_eff k_c κ / k_c) (𝓝[>] 0) (𝓝 1)` (hence iterated limit `= 1`);
   - `∀ κ ∈ (0, β]`, `Tendsto (fun k_c => k_eff k_c κ / k_c) (𝓝[>] 0) atTop` (`+∞`). -/
theorem thm1b_mirror_and_noncommuting_limits
    {L n σ T0 β g1 g2 : ℝ}
    (hL : 0 < L) (hn : 0 < n) (hσ : 0 < σ) (hT0 : 0 < T0) (hβ : 0 < β)
    (hg1 : g1 < 1) (hg2 : g2 < 1)
    (keff : ℝ → ℝ → ℝ)
    (hbounds : ∀ kc κ : ℝ, 0 < kc → 0 ≤ κ → κ ≤ β →
      let βtr := κ + (1 - g1) * (β - κ)
      let β2 := κ + (1 - g2) * (β - κ)
      let kR := kR_gray n σ T0 βtr
      let γBL := gammaBL kc kR κ βtr
      let γD := gammaDual kc kR κ βtr β2
      max (if 0 < κ then Kfunc kc kR L γD 0 else 0) kc ≤ keff kc κ ∧
      keff kc κ ≤ Kfunc kc kR L γBL 0) :
    (∀ kc : ℝ, 0 < kc → keff kc 0 = kc) ∧
    (∀ kc κ : ℝ, 0 < kc → 0 < κ → κ ≤ β →
      let βtr := κ + (1 - g1) * (β - κ)
      let β2 := κ + (1 - g2) * (β - κ)
      let kR := kR_gray n σ T0 βtr
      let γBL := gammaBL kc kR κ βtr
      let γD := gammaDual kc kR κ βtr β2
      (kc + kR) / (1 + (kR / kc) * tanhDiv (γD * L / 2)) ≤ keff kc κ ∧
      keff kc κ ≤ (kc + kR) / (1 + (kR / kc) * tanhDiv (γBL * L / 2))) ∧
    (∀ kc : ℝ, 0 < kc →
      Tendsto (fun κ => keff kc κ / kc) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ κ : ℝ, 0 < κ → κ ≤ β →
      Tendsto (fun kc => keff kc κ / kc) (𝓝[>] 0) atTop) := by
  have hmirror : ∀ kc κ : ℝ, 0 < kc → 0 < κ → κ ≤ β →
      let βtr := κ + (1 - g1) * (β - κ)
      let β2 := κ + (1 - g2) * (β - κ)
      let kR := kR_gray n σ T0 βtr
      let γBL := gammaBL kc kR κ βtr
      let γD := gammaDual kc kR κ βtr β2
      (kc + kR) / (1 + (kR / kc) * tanhDiv (γD * L / 2)) ≤ keff kc κ ∧
      keff kc κ ≤ (kc + kR) / (1 + (kR / kc) * tanhDiv (γBL * L / 2)) := by
    intro kc κ hc hk hkb
    have h := hbounds kc κ hc hk.le hkb
    dsimp only at h ⊢
    rw [if_pos hk, max_le_iff] at h
    exact ⟨by simpa only [mirror_Kfunc] using h.1.1,
      by simpa only [mirror_Kfunc] using h.2⟩
  refine ⟨?_, hmirror, ?_, ?_⟩
  · intro kc hc
    have h := hbounds kc 0 hc le_rfl hβ.le
    let b := 0 + (1 - g1) * (β - 0)
    let r := kR_gray n σ T0 b
    have hg : 0 < 1 - g1 := sub_pos.mpr hg1
    have hb : 0 < b := by
      dsimp [b]
      simpa using mul_pos hg hβ
    have hr : 0 < r := by dsimp only [r, kR_gray]; positivity
    have hu : keff kc 0 ≤ Kfunc kc r L (gammaBL kc r 0 b) 0 := h.2
    have hz : gammaBL kc r 0 b = 0 := by simp [gammaBL]
    rw [hz, mirror_zero_aux hc hr] at hu
    exact le_antisymm hu ((le_max_right _ _).trans h.1)
  · intro kc hc
    apply mirror_small_absorption hL hn hσ hT0 hβ hg1 hc (keff kc)
    intro κ hk hkb
    exact ⟨(le_max_right _ _).trans (hbounds kc κ hc hk.le hkb).1,
      (hmirror kc κ hc hk hkb).2⟩
  · intro κ hk hkb
    let b := κ + (1 - g1) * (β - κ)
    let b₂ := κ + (1 - g2) * (β - κ)
    let r := kR_gray n σ T0 b
    have hdiff : 0 ≤ β - κ := sub_nonneg.mpr hkb
    have hg1' : 0 < 1 - g1 := sub_pos.mpr hg1
    have hg2' : 0 < 1 - g2 := sub_pos.mpr hg2
    have hb : 0 < b := by dsimp [b]; positivity
    have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
    have hr : 0 < r := by dsimp only [r, kR_gray]; positivity
    apply mirror_large_ratio hr hk hb hb₂ hL (fun c => keff c κ)
    intro c hc
    exact (hmirror c κ hc hk hkb).1

end RadiativeConductiveFiveLaws
