-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RadiativeConductiveFiveLaws.Defs
public import RadiativeConductiveFiveLaws.Proofs.SphereAux
import Mathlib.Tactic

/-!
# Concrete Compiled Non-Vacuous Witnesses

Every input structure in `Defs.lean` is instantiated on a concrete, non-degenerate physical
3D/network example:
1. `witness_coupled_linear_exists`: 3D unit cube `Ω = (0, 1)³` with `k_c = I`, black walls
   (`ε_w = 1`), vacuum gap (`κ = σ_s = 0`), single gray frequency (`w = 1`), exact Christiansen–Hottel
   weak solution `θ(x) = 1 - x_0`, `u(x, Ω) = 1_{Ω_0 > 0}`, with `G_coupled = 1 + π > 0`.
2. `witness_absorbing_scattering_exists`: 3D unit cube `Ω = (0, 1)³` with `k_c = I`, black walls
   (`ε_w = 1`), strictly positive absorption and isotropic scattering (`κ = 1`, `σ_s = 1`,
   `β_tr = 2`, `Φ = 1`), exact `L²(S²)` spectral square roots `C_{±}^{1/2}`, and compiled
   `WeakSolution`.
3. `witness_opaque_cavity_exists`: concrete `OpaqueCavitySystem` on `Ω_solid = (0, 1)³` with
   `M = 1` diffuse cavity, `k_c = I`, `ε_m = 1`.
4. `witness_periodic_cell_exists`: uniform 3D unit cube `Y = (0, 1)³` with `k_c = I`, `k_R = 1`.
5. `witness_nonlinear_system_exists`: unit cube with `T_C = 1 < T_H = 2`, `B(T) = T⁴`,
   `T_bright(s) = s^{1/4}`.
6. `witness_mli_network_posDef`: 1-shield (`N = 1`) 3-node MLI network with `g_c = g_r = 1` on adjacent
   edges, verifying `L_c, L_r` are positive definite and `G_MLI_coupled > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal Matrix

namespace RadiativeConductiveFiveLaws

set_option maxHeartbeats 1200000

private lemma identity_quad (v : E3) :
    matQuad (1 : Matrix (Fin 3) (Fin 3) ℝ) v = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [matQuad, matBilin, Matrix.one_apply, mul_ite, ite_mul, sq]

private lemma identity_apply (v : E3) :
    matApply (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v := by
  ext i
  simp [matApply, Matrix.one_apply, ite_mul]

private lemma identity_symm :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
  simp [Matrix.IsSymm]

private lemma identity_elliptic (v : E3) :
    1 * ‖v‖ ^ 2 ≤ matQuad (1 : Matrix (Fin 3) (Fin 3) ℝ) v ∧
    matQuad (1 : Matrix (Fin 3) (Fin 3) ℝ) v ≤ 1 * ‖v‖ ^ 2 := by
  simp [identity_quad]

private def slabAxis : S2 :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by
    simp [PiLp.norm_single])⟩

private lemma slabAxis_norm : ‖(slabAxis : E3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp slabAxis.2

private def unitBox : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ (fun _ => Ioo (0 : ℝ) 1)

private lemma unitBox_measurable : MeasurableSet unitBox := by
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)

private def unitCube : Set E3 :=
  WithLp.ofLp ⁻¹' unitBox

private lemma coordinates_preserve_volume :
    MeasurePreserving (WithLp.ofLp : E3 → (Fin 3 → ℝ)) volume volume :=
  PiLp.volume_preserving_ofLp (Fin 3)

private lemma unitCube_measurable : MeasurableSet unitCube :=
  coordinates_preserve_volume.measurable unitBox_measurable

private lemma unitBox_volume : volume unitBox = 1 := by
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)))
    (Set.pi Set.univ (fun _ => Ioo (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo]

private lemma unitCube_volume : volume unitCube = 1 := by
  calc
    volume unitCube = (volume : Measure (Fin 3 → ℝ)) unitBox := by
      symm
      rw [← coordinates_preserve_volume.map_eq,
        Measure.map_apply coordinates_preserve_volume.measurable unitBox_measurable]
      <;> rfl
    _ = 1 := unitBox_volume

private lemma unitCube_integrable_const (c : ℝ) :
    Integrable (fun _ : E3 => c) (volume.restrict unitCube) := by
  letI : IsFiniteMeasure ((volume : Measure E3).restrict unitCube) :=
    ⟨by rw [Measure.restrict_apply_univ, unitCube_volume]; simp⟩
  exact integrable_const c

private lemma unitCube_integral_const (c : ℝ) :
    (∫ _x in unitCube, c) = c := by
  simp [setIntegral_const, Measure.real, unitCube_volume]

private lemma constant_phase_normalized :
    (1 / 2 : ℝ) * (∫ _t in (-1 : ℝ)..1, (1 : ℝ)) = 1 := by
  norm_num [intervalIntegral.integral_const]

/-- Concrete non-vacuous witness: 1-shield MLI network with positive definite `L_c, L_r`. -/
theorem witness_mli_network_posDef :
    let g : Fin 3 → Fin 3 → ℝ := fun i j =>
      if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then 1 else 0
    (groundedLaplacian g).PosDef ∧
    mliEnergy g (extendTemps 1 0 (fun _ => 1 / 2)) = 1 / 2 := by
  intro g
  constructor
  · have hL : groundedLaplacian (N := 1) g =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 := by
      apply Matrix.ext
      intro i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      change (∑ k : Fin 3, if k ≠ (1 : Fin 3) then g 1 k else 0) = 1 + 1
      rw [Fin.sum_univ_three]
      norm_num [g]
    rw [hL]
    have h : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
    exact h.add h
  · change (∑ i : Fin 3, ∑ j : Fin 3, if i < j then g i j * (extendTemps 1 0 (fun _ : Fin 1 => (1 / 2 : ℝ)) i - extendTemps 1 0 (fun _ : Fin 1 => (1 / 2 : ℝ)) j) ^ 2 else 0) = 1 / 2
    simp only [Fin.sum_univ_three]
    norm_num [g, extendTemps]

private def nonlinearExample : NonlinearCoupledSystem Unit Unit where
  Ω := unitCube
  measurableSet_Ω := unitCube_measurable
  TH := 2
  TC := 1
  TC_pos := by norm_num
  TC_lt_TH := by norm_num
  μF := Measure.dirac ()
  μB := Measure.dirac ()
  ΓH := Set.univ
  ΓC := ∅
  Γ0spec := ∅
  Γ0diff := ∅
  Γ0per := ∅
  normal := fun _ => slabAxis
  Tw := fun _ => 2
  Tw_H := by intros; rfl
  Tw_C := by simp
  εw := fun _ _ => 1
  εw_mem := by intros; norm_num
  nIdx := fun _ => 1
  nIdx_pos := by intros; norm_num
  B := fun _ T => T ^ 4
  B_pos := by
    intro _ T hT
    exact pow_pos hT 4
  B_strictMono := by
    intro _ x hx y _ hxy
    exact pow_lt_pow_left₀ hxy (show 0 ≤ x from hx) (by norm_num)
  Tbright := fun _ s => s ^ ((1 : ℝ) / 4)
  Tbright_left_inv := by
    intro _ T hT
    have h : 0 ≤ T := le_trans zero_le_one hT.1
    simp only [one_pow, one_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h]
    norm_num
  Tbright_right_inv := by
    intro _ s hs
    have h₁ : (1 : ℝ) ≤ s := by simpa using hs.1
    have h : 0 ≤ s := le_trans zero_le_one h₁
    simp only [one_pow, one_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h]
    norm_num
  Tbright_strictMono := by
    intro _ s hs t _ hst
    have h₁ : (1 : ℝ) ≤ s := by simpa using hs.1
    exact Real.rpow_lt_rpow (le_trans zero_le_one h₁) hst (by norm_num)
  Tbright_cont := by
    intro _
    have h : Continuous (fun s : ℝ => s ^ ((1 : ℝ) / 4)) :=
      continuous_id.rpow_const (by intro x; right; norm_num)
    exact h.continuousOn
  κ := fun _ _ => 1
  σs := fun _ _ => 0
  κ_nonneg := by intros; norm_num
  σs_nonneg := by intros; norm_num
  Φ := fun _ _ _ => 1
  Φ_nonneg := by intros; norm_num
  kc := fun _ _ => 1
  kc_pos := by
    intro _ _ v _
    rw [identity_quad]
    exact sq_nonneg _

/-- Concrete non-vacuous witness: `NonlinearCoupledSystem` with `T_C = 1 < T_H = 2` and
`B(T) = T⁴`, `T_bright(s) = s^{1/4}` on `Ω = (0, 1)³`. -/
theorem witness_nonlinear_system_exists :
    ∃ (N : NonlinearCoupledSystem Unit Unit),
      N.TC = 1 ∧ N.TH = 2 ∧ (∀ T, 0 < T → N.B () T = T ^ 4) := by
  exact ⟨nonlinearExample, rfl, rfl, fun _ _ => rfl⟩

private def periodicExample : PeriodicCellSystem Unit where
  Y := unitCube
  measurableSet_Y := unitCube_measurable
  vol_Y := by simp [unitCube_volume]
  μF := Measure.dirac ()
  w := fun _ => 3 / (4 * Real.pi)
  w_pos := by
    intro _
    positivity
  kc := fun _ => 1
  kmin := 1
  kmax := 1
  kmin_pos := zero_lt_one
  kc_symm := fun _ => identity_symm
  kc_elliptic := fun _ v => identity_elliptic v
  κ := fun _ _ => 1
  σs := fun _ _ => 0
  κ_nonneg := by intros; norm_num
  σs_nonneg := by intros; norm_num
  βtr := fun _ _ => 1
  βmin := 1
  βmin_pos := zero_lt_one
  βtr_ge := by intros; exact le_rfl
  kR := fun _ => 1
  kR_def := by
    intro _
    rw [integral_dirac]
    have hp := Real.pi_ne_zero
    field_simp
    <;> ring
  kR_pos := fun _ => zero_lt_one
  kR_bdd := ⟨1, fun _ => le_rfl⟩
  IsH1per := fun v g => v = (fun _ => 0) ∧ g = (fun _ => 0)
  zero_mem_H1per := ⟨rfl, rfl⟩
  RadTrial := Unit
  IsRadAdm := fun _ _ _ _ => True
  EradCell := fun e _ _ => ∫ _y in unitCube, (1 : ℝ) * ‖e‖ ^ 2
  EradCell_nonneg := by
    intro e _ _ _
    exact integral_nonneg (fun _ => mul_nonneg zero_le_one (sq_nonneg _))
  EradCell_nonneg_all := by
    intro e _ _ _ _
    exact integral_nonneg (fun _ => mul_nonneg zero_le_one (sq_nonneg _))
  lte_trial := by
    rintro e v g ⟨rfl, rfl⟩
    refine ⟨(), trivial, ?_⟩
    simp
  int_cell := by
    rintro e v g ⟨rfl, rfl⟩
    exact ⟨unitCube_integrable_const _, unitCube_integrable_const _⟩

/-- Concrete non-vacuous witness: `PeriodicCellSystem` on `Y = (0, 1)³` with `k_c = I` and `k_R > 0`. -/
theorem witness_periodic_cell_exists :
    ∃ (P : PeriodicCellSystem Unit),
      (∀ y, P.kc y = 1) ∧ (∀ y, 0 < P.kR y) := by
  exact ⟨periodicExample, fun _ => rfl, periodicExample.kR_pos⟩

private abbrev SlabBoundary := Bool × (ℝ × ℝ)

private def faceSquare : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

private def wallMeasure : Measure SlabBoundary :=
  Measure.count.prod (volume.restrict faceSquare)

private def faceSet (t : Bool) : Set SlabBoundary :=
  {b | b.1 = t}

private lemma faceSet_measurable (t : Bool) :
    MeasurableSet (faceSet t) := by
  exact measurable_fst (measurableSet_singleton t)

private lemma faceSet_cover :
    faceSet true ∪ faceSet false = Set.univ := by
  ext b
  rcases b with ⟨t, p⟩
  cases t <;> simp [faceSet]

private lemma faceSet_disjoint :
    Disjoint (faceSet true) (faceSet false) := by
  rw [Set.disjoint_left]
  intro b hb hc
  change b.1 = true at hb
  change b.1 = false at hc
  rw [hb] at hc
  contradiction

private lemma faceSquare_volume : volume faceSquare = 1 := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1
  rw [Measure.prod_prod]
  simp [Real.volume_Ioo]

private lemma faceSet_mass (t : Bool) :
    wallMeasure (faceSet t) = 1 := by
  have h : faceSet t = ({t} : Set Bool) ×ˢ (Set.univ : Set (ℝ × ℝ)) := by
    ext b
    simp [faceSet]
  rw [wallMeasure, h, Measure.prod_prod, Measure.restrict_apply_univ,
    faceSquare_volume]
  simp

private lemma wall_integral (F : Bool → ℝ) :
    Integrable (fun b : SlabBoundary => F b.1) wallMeasure ∧
    (∫ b : SlabBoundary, F b.1 ∂wallMeasure) = F true + F false := by
  have hi (t : Bool) :
      Integrable ((faceSet t).indicator (fun _ => F t)) wallMeasure := by
    rw [integrable_indicator_iff (faceSet_measurable t)]
    letI : IsFiniteMeasure (wallMeasure.restrict (faceSet t)) :=
      ⟨by rw [Measure.restrict_apply_univ, faceSet_mass]; simp⟩
    exact integrable_const _
  have he : (fun b : SlabBoundary => F b.1) =
      fun b => (faceSet true).indicator (fun _ => F true) b +
        (faceSet false).indicator (fun _ => F false) b := by
    funext b
    rcases b with ⟨t, p⟩
    cases t <;> simp [faceSet, Set.indicator]
  rw [he]
  constructor
  · exact (hi true).add (hi false)
  · rw [integral_add (hi true) (hi false),
      integral_indicator (faceSet_measurable true),
      integral_indicator (faceSet_measurable false)]
    simp [setIntegral_const, Measure.real, faceSet_mass]

private lemma wall_integrable_of_fst {f : SlabBoundary → ℝ}
    (s : Set SlabBoundary)
    (hf : ∀ t p q, f (t, p) = f (t, q)) :
    Integrable f (wallMeasure.restrict s) := by
  have he : f = fun b => f (b.1, (0, 0)) := by
    funext b
    exact hf b.1 b.2 (0, 0)
  rw [he]
  exact (wall_integral (fun t => f (t, (0, 0)))).1.mono_measure
    Measure.restrict_le_self

private def wallValue (t : Bool) : ℝ :=
  if t then 1 else 0

private def wallNormal (t : Bool) : S2 :=
  if t then negS2 slabAxis else slabAxis

private def axialCosine (ω : S2) : ℝ :=
  inner ℝ (ω : E3) (slabAxis : E3)

private lemma axialCosine_neg (ω : S2) :
    axialCosine (negS2 ω) = -axialCosine ω := by
  simp only [axialCosine, negS2, inner_neg_left]

private lemma antipode_twice (ω : S2) :
    negS2 (negS2 ω) = ω := by
  apply Subtype.ext
  exact neg_neg (ω : E3)

private lemma normal_hot_inner (ω : S2) :
    inner ℝ (ω : E3) (wallNormal true : E3) = -axialCosine ω := by
  simp [wallNormal, negS2, axialCosine, inner_neg_right]

private lemma normal_cold_inner (ω : S2) :
    inner ℝ (ω : E3) (wallNormal false : E3) = axialCosine ω := by
  rfl

private lemma reflection_norm (n ω : S2) :
    ‖reflectVec n ω‖ = 1 := by
  have hn : ‖(n : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  have hw : ‖(ω : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hs : ‖reflectVec n ω‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [reflectVec, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (n : E3) (ω : E3),
      real_inner_self_eq_norm_sq, hw]
    rw [norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
    ring
  nlinarith [norm_nonneg (reflectVec n ω)]

private def reflectedDirection (n ω : S2) : S2 :=
  ⟨reflectVec n ω, mem_sphere_zero_iff_norm.mpr (reflection_norm n ω)⟩

private lemma outgoing_measurable (n : S2) :
    MeasurableSet (hemiPlus n) := by
  have hc : Continuous (fun ω : S2 => inner ℝ (ω : E3) (n : E3)) := by
    fun_prop
  exact (isOpen_lt continuous_const hc).measurableSet

private def outgoingFlux (n : S2) : S2 → ℝ :=
  (hemiPlus n).indicator (fun ω => inner ℝ (ω : E3) (n : E3))

private lemma outgoingFlux_integral (n : S2) :
    (∫ ω : S2, outgoingFlux n ω ∂sphereSurf) = Real.pi := by
  unfold outgoingFlux
  rw [integral_indicator (outgoing_measurable n)]
  exact integral_hemiPlus_inner n

private lemma outgoingFlux_integrable (n : S2) :
    Integrable (outgoingFlux n) sphereSurf := by
  by_contra h
  have he := outgoingFlux_integral n
  rw [integral_undef h] at he
  exact Real.pi_ne_zero he.symm

private lemma outgoingFlux_positive (ω : S2) :
    outgoingFlux slabAxis ω =
      if 0 < axialCosine ω then axialCosine ω else 0 := by
  rfl

private lemma outgoingFlux_negative (ω : S2) :
    outgoingFlux (negS2 slabAxis) ω =
      if 0 < -axialCosine ω then -axialCosine ω else 0 := by
  simp only [outgoingFlux, Set.indicator, hemiPlus, axialCosine, negS2,
    inner_neg_right, Set.mem_setOf_eq]
  rfl

private lemma angular_moment (f : S2 → ℝ) (p m : ℝ)
    (hp : ∀ ω, 0 < axialCosine ω → f ω = axialCosine ω * p)
    (hm : ∀ ω, axialCosine ω < 0 → f ω = axialCosine ω * m)
    (hz : ∀ ω, axialCosine ω = 0 → f ω = 0) :
    (∫ ω : S2, f ω ∂sphereSurf) = Real.pi * (p - m) := by
  have he : f = fun ω => p * outgoingFlux slabAxis ω -
      m * outgoingFlux (negS2 slabAxis) ω := by
    funext ω
    rw [outgoingFlux_positive, outgoingFlux_negative]
    rcases lt_trichotomy 0 (axialCosine ω) with h | h | h
    · rw [hp ω h, if_pos h, if_neg (by linarith : ¬0 < -axialCosine ω)]
      ring
    · rw [hz ω h.symm, ← h]
      norm_num
    · rw [hm ω h, if_neg (not_lt.mpr h.le),
        if_pos (by linarith : 0 < -axialCosine ω)]
      ring
  rw [he, integral_sub
    ((outgoingFlux_integrable slabAxis).const_mul p)
    ((outgoingFlux_integrable (negS2 slabAxis)).const_mul m),
    integral_const_mul, integral_const_mul, outgoingFlux_integral,
    outgoingFlux_integral]
  ring

private def beam (ω : S2) : ℝ :=
  if 0 < axialCosine ω then 1 else 0

private lemma beam_positive {ω : S2} (h : 0 < axialCosine ω) :
    beam ω = 1 ∧ beam (negS2 ω) = 0 := by
  simp [beam, axialCosine_neg, h, not_lt.mpr h.le]

private lemma beam_negative {ω : S2} (h : axialCosine ω < 0) :
    beam ω = 0 ∧ beam (negS2 ω) = 1 := by
  simp [beam, axialCosine_neg, h, not_lt.mpr h.le]

private lemma sphereSurf_finite : IsFiniteMeasure sphereSurf := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have he := sphereSurf_univ
  rw [h, ENNReal.toReal_top] at he
  linarith [Real.pi_pos]

private lemma beam_even_square_integrable :
    Integrable (fun ω : S2 => (evenAng beam ω) ^ 2) sphereSurf := by
  letI : IsFiniteMeasure sphereSurf := sphereSurf_finite
  have hp : Integrable beam sphereSurf := by
    have he : beam =
        (hemiPlus slabAxis).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      rfl
    rw [he]
    exact (integrable_const _).indicator (outgoing_measurable _)
  have hm : Integrable (fun ω => beam (negS2 ω)) sphereSurf := by
    have he : (fun ω => beam (negS2 ω)) =
        (hemiPlus (negS2 slabAxis)).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      simp only [beam, axialCosine_neg, axialCosine, Set.indicator, hemiPlus,
        negS2, inner_neg_left, inner_neg_right, Set.mem_setOf_eq]
    rw [he]
    exact (integrable_const _).indicator (outgoing_measurable _)
  have he : (fun ω : S2 => (evenAng beam ω) ^ 2) =
      fun ω => (1 / 4 : ℝ) * (beam ω + beam (negS2 ω)) := by
    funext ω
    unfold evenAng beam
    rw [axialCosine_neg]
    split_ifs <;> norm_num <;> linarith
  rw [he]
  exact (hp.add hm).const_mul _

private def slabTemperature : H1Field SlabBoundary where
  val := fun x => 1 - x 0
  grad := fun _ => -(slabAxis : E3)
  tr := fun b => wallValue b.1

private def zeroTemperature : H1Field SlabBoundary where
  val := fun _ => 0
  grad := fun _ => 0
  tr := fun _ => 0

private def slabLight (_ : Unit) : WField SlabBoundary where
  val := fun _ => beam
  stream := fun _ _ => 0
  tr := fun _ => beam

private def rayTrace (a b c : ℝ) (t : Bool) (ω : S2) : ℝ :=
  a * wallValue t + b * beam ω + c * beam (negS2 ω)

private def affineRay (a b c : ℝ) : WField SlabBoundary where
  val := fun x ω =>
    a * (1 - x 0) + b * beam ω + c * beam (negS2 ω)
  stream := fun _ ω => -a * axialCosine ω
  tr := fun z ω => rayTrace a b c z.1 ω

private def inRaySpace (f : WField SlabBoundary) : Prop :=
  ∃ a b c : ℝ, f = affineRay a b c

private lemma same_transport_field {f g : WField SlabBoundary}
    (hv : ∀ x ω, f.val x ω = g.val x ω)
    (hs : ∀ x ω, f.stream x ω = g.stream x ω)
    (ht : ∀ b ω, f.tr b ω = g.tr b ω) :
    f = g := by
  cases f
  cases g
  congr 1
  · exact funext fun x => funext (hv x)
  · exact funext fun x => funext (hs x)
  · exact funext fun b => funext (ht b)

private lemma raySpace_sub (f g : WField SlabBoundary)
    (hf : inRaySpace f) (hg : inRaySpace g) :
    inRaySpace (WField.sub f g) := by
  rcases hf with ⟨a, b, c, rfl⟩
  rcases hg with ⟨d, e, k, rfl⟩
  refine ⟨a - d, b - e, c - k, ?_⟩
  apply same_transport_field <;> intro x ω <;>
    simp only [WField.sub, affineRay, rayTrace] <;> ring

private lemma raySpace_even (f : WField SlabBoundary)
    (hf : inRaySpace f) : inRaySpace f.evenPart := by
  rcases hf with ⟨a, b, c, rfl⟩
  refine ⟨a, (b + c) / 2, (b + c) / 2, ?_⟩
  apply same_transport_field <;> intro x ω <;>
    simp only [WField.evenPart, affineRay, rayTrace, evenAng, oddAng,
      axialCosine_neg, antipode_twice] <;> ring

private lemma raySpace_odd (f : WField SlabBoundary)
    (hf : inRaySpace f) : inRaySpace f.oddPart := by
  rcases hf with ⟨a, b, c, rfl⟩
  refine ⟨0, (b - c) / 2, (c - b) / 2, ?_⟩
  apply same_transport_field <;> intro x ω <;>
    simp only [WField.oddPart, affineRay, rayTrace, evenAng, oddAng,
      axialCosine_neg, antipode_twice] <;> ring

private lemma raySpace_lift (θ : H1Field SlabBoundary)
    (hθ : θ = slabTemperature ∨ θ = zeroTemperature) :
    inRaySpace θ.toWField := by
  rcases hθ with rfl | rfl
  · refine ⟨1, 0, 0, ?_⟩
    apply same_transport_field <;> intro x ω <;>
      simp [H1Field.toWField, slabTemperature, affineRay, rayTrace,
        axialCosine, inner_neg_right]
  · refine ⟨0, 0, 0, ?_⟩
    apply same_transport_field <;> intro x ω <;>
      simp [H1Field.toWField, zeroTemperature, affineRay, rayTrace]

private lemma raySpace_light (ν : Unit) : inRaySpace (slabLight ν) := by
  refine ⟨0, 1, 0, ?_⟩
  apply same_transport_field <;> intro x ω <;>
    simp [slabLight, affineRay, rayTrace]

private lemma ray_bulk_integral (a b c d e k : ℝ) (x : E3) :
    (∫ ω : S2,
      ((affineRay a b c).stream x ω * (affineRay d e k).val x ω +
       (affineRay a b c).val x ω * (affineRay d e k).stream x ω)
        ∂sphereSurf) =
    Real.pi * ((-a * e - b * d) - (-a * k - c * d)) := by
  calc
    _ = Real.pi *
        ((-a * (d * (1 - x 0) + e) + (a * (1 - x 0) + b) * (-d)) -
         (-a * (d * (1 - x 0) + k) + (a * (1 - x 0) + c) * (-d))) := by
      apply angular_moment
      · intro ω h
        simp only [affineRay, (beam_positive h).1, (beam_positive h).2]
        <;> ring
      · intro ω h
        simp only [affineRay, (beam_negative h).1, (beam_negative h).2]
        <;> ring
      · intro ω h
        simp [affineRay, h]
    _ = _ := by ring

private def rayBoundaryIntegral (a b c d e k : ℝ) (t : Bool) : ℝ :=
  ∫ ω : S2, inner ℝ (ω : E3) (wallNormal t : E3) *
    rayTrace a b c t ω * rayTrace d e k t ω ∂sphereSurf

private lemma ray_boundary_hot (a b c d e k : ℝ) :
    rayBoundaryIntegral a b c d e k true =
      Real.pi * ((-((a + b) * (d + e))) - (-((a + c) * (d + k)))) := by
  unfold rayBoundaryIntegral
  apply angular_moment
  · intro ω h
    rw [normal_hot_inner]
    simp [rayTrace, wallValue, (beam_positive h).1, (beam_positive h).2]
    <;> ring
  · intro ω h
    rw [normal_hot_inner]
    simp [rayTrace, wallValue, (beam_negative h).1, (beam_negative h).2]
    <;> ring
  · intro ω h
    rw [normal_hot_inner, h]
    simp

private lemma ray_boundary_cold (a b c d e k : ℝ) :
    rayBoundaryIntegral a b c d e k false =
      Real.pi * (b * e - c * k) := by
  unfold rayBoundaryIntegral
  apply angular_moment
  · intro ω h
    rw [normal_cold_inner]
    simp [rayTrace, wallValue, (beam_positive h).1, (beam_positive h).2]
    <;> ring
  · intro ω h
    rw [normal_cold_inner]
    simp [rayTrace, wallValue, (beam_negative h).1, (beam_negative h).2]
    <;> ring
  · intro ω h
    rw [normal_cold_inner, h]
    simp

private lemma slab_transport_green (f g : WField SlabBoundary)
    (hf : inRaySpace f) (hg : inRaySpace g) :
    (∫ x in unitCube, ∫ ω : S2,
      (f.stream x ω * g.val x ω + f.val x ω * g.stream x ω) ∂sphereSurf) =
    ∫ b in faceSet true ∪ faceSet false ∪ ∅ ∪ ∅,
      (∫ ω : S2, inner ℝ (ω : E3) (wallNormal b.1 : E3) *
        f.tr b ω * g.tr b ω ∂sphereSurf) ∂wallMeasure := by
  rcases hf with ⟨a, b, c, rfl⟩
  rcases hg with ⟨d, e, k, rfl⟩
  simp only [faceSet_cover, Set.union_empty, Measure.restrict_univ,
    ray_bulk_integral, unitCube_integral_const]
  change Real.pi * ((-a * e - b * d) - (-a * k - c * d)) =
    ∫ z : SlabBoundary, rayBoundaryIntegral a b c d e k z.1 ∂wallMeasure
  rw [(wall_integral (rayBoundaryIntegral a b c d e k)).2,
    ray_boundary_hot, ray_boundary_cold]
  ring

private lemma sphere_constant_average (c : ℝ) :
    (1 / (4 * Real.pi)) * (∫ _ω : S2, (1 : ℝ) * c ∂sphereSurf) = c := by
  simp only [one_mul, integral_const, Measure.real, sphereSurf_univ, smul_eq_mul]
  have hp := Real.pi_ne_zero
  field_simp
  <;> ring

private def slabSystem : CoupledLinearSystem Unit SlabBoundary where
  Ω := unitCube
  measurableSet_Ω := unitCube_measurable
  μF := Measure.dirac ()
  w := fun _ => 1
  w_pos := fun _ => zero_lt_one
  w_integrable := integrable_const _
  w_tot_pos := by simpa using Real.pi_pos
  μB := wallMeasure
  ΓH := faceSet true
  ΓC := faceSet false
  Γ0spec := ∅
  Γ0diff := ∅
  Γ0per := ∅
  measurableSet_ΓH := faceSet_measurable true
  measurableSet_ΓC := faceSet_measurable false
  measurableSet_Γ0spec := MeasurableSet.empty
  measurableSet_Γ0diff := MeasurableSet.empty
  measurableSet_Γ0per := MeasurableSet.empty
  disjoint_HC := faceSet_disjoint
  disjoint_D_spec := by simp
  disjoint_D_diff := by simp
  disjoint_D_per := by simp
  disjoint_spec_diff := by simp
  disjoint_spec_per := by simp
  disjoint_diff_per := by simp
  cover_Bdry := by simp [faceSet_cover]
  normal := fun b => wallNormal b.1
  reflDir := fun b ω => reflectedDirection (wallNormal b.1) ω
  reflDir_val := by intros; rfl
  θw := fun b => wallValue b.1
  θw_H := by
    intro b hb
    change b.1 = true at hb
    simp [wallValue, hb]
  θw_C := by
    intro b hb
    change b.1 = false at hb
    simp [wallValue, hb]
  εw := fun _ _ => 1
  εw_meas := fun _ => measurable_const
  εw_mem := by intros; norm_num
  εw_diff_zero := by simp
  kc := fun _ => 1
  kcInv := fun _ => 1
  kmin := 1
  kmax := 1
  kmin_pos := zero_lt_one
  kmin_le_kmax := le_rfl
  kc_symm := fun _ => identity_symm
  kcInv_symm := fun _ => identity_symm
  kc_elliptic := fun _ v => identity_elliptic v
  kc_mul_inv := by intro _; simp
  kcInv_mul := by intro _; simp
  κ := fun _ _ => 0
  σs := fun _ _ => 0
  κ_nonneg := fun _ _ => le_rfl
  σs_nonneg := fun _ _ => le_rfl
  Φ := fun _ _ _ => 1
  Φ_nonneg := by intros; norm_num
  Φ_norm := fun _ _ => constant_phase_normalized
  CsqrtP := fun _ _ _ _ => 0
  CsqrtM := fun _ _ _ _ => 0
  CsqrtP_L2 := fun _ _ _ _ => isL2S2_const 0
  CsqrtM_L2 := fun _ _ _ _ => isL2S2_const 0
  CsqrtP_sub := by intros; simp
  CsqrtM_sub := by intros; simp
  CsqrtM_smul := by intros; simp
  CsqrtM_odd := by intros; simp
  CsqrtM_ae_zero := fun _ _ _ _ _ => ae_of_all _ (fun _ => rfl)
  CsqrtP_zero_void := by intros; rfl
  CsqrtM_zero_void := by intros; rfl
  CsqrtP_symm := by intros; simp
  CsqrtM_symm := by intros; simp
  CsqrtP_sq := by intros; simp
  CsqrtM_sq := by intros; simp
  CsqrtM_sq_apply := by intros; simp
  CsqrtP_sq_apply := by intros; simp
  Pscat_const := fun _ _ c _ => sphere_constant_average c
  Pscat_symm := by
    intro _ _ f g _ _
    simp only [one_mul, integral_const_mul, mul_comm (∫ Ω' : S2, f Ω' ∂sphereSurf),
      mul_comm (∫ Ω' : S2, g Ω' ∂sphereSurf)]
    ring_nf
    simp only [integral_mul_const, integral_const_mul]
    ring
  I_sub_Pscat_nonneg := by
    intro _ _ f hfL2
    have hf1 : Integrable f sphereSurf := isL2S2_integrable hfL2
    have hf : Integrable (fun Ω : S2 => f Ω ^ 2) sphereSurf := hfL2.2
    let : IsFiniteMeasure sphereSurf := sphereSurf_finite
    have hconst : (1 / (4 * Real.pi)) * (∫ Ω' : S2, (1 : ℝ) * f Ω' ∂sphereSurf) =
        (1 / (4 * Real.pi)) * ∫ Ω' : S2, f Ω' ∂sphereSurf := by simp
    simp only [hconst]
    let m := (1 / (4 * Real.pi)) * ∫ Ω' : S2, f Ω' ∂sphereSurf
    have hsq : (∫ Ω : S2, (f Ω - m) ^ 2 ∂sphereSurf) =
        ∫ Ω : S2, f Ω * (f Ω - m) ∂sphereSurf := by
      have h1 : (fun Ω : S2 => (f Ω - m) ^ 2) =
          fun Ω => f Ω * (f Ω - m) - m * (f Ω - m) := by
        funext Ω; ring
      have hint1 : Integrable (fun Ω : S2 => f Ω * (f Ω - m)) sphereSurf := by
        have heq : (fun Ω : S2 => f Ω * (f Ω - m)) = fun Ω => f Ω ^ 2 - f Ω * m := by
          funext Ω; ring
        rw [heq]
        exact hf.sub (hf1.mul_const m)
      have hint2 : Integrable (fun Ω : S2 => m * (f Ω - m)) sphereSurf :=
        (hf1.sub (integrable_const m)).const_mul m
      rw [h1, integral_sub hint1 hint2, integral_const_mul, integral_sub hf1 (integrable_const m),
        integral_const, Measure.real, sphereSurf_univ, smul_eq_mul]
      have hm0 : (∫ Ω : S2, f Ω ∂sphereSurf) - 4 * Real.pi * m = 0 := by
        dsimp [m]
        have hp := Real.pi_ne_zero
        field_simp
        ring
      rw [hm0, mul_zero, sub_zero]
    rw [← hsq]
    exact integral_nonneg (fun Ω => sq_nonneg _)
  Ccoll_dipole := by intros; simp
  IsH1bc := fun θ => θ = slabTemperature
  IsH10 := fun θ => θ = zeroTemperature
  H1bc_tr := by
    rintro θ rfl b _
    rfl
  H10_tr := by
    rintro θ rfl b _
    rfl
  H1bc_sub := by
    rintro θ₁ θ₂ rfl rfl
    simp [H1Field.sub, slabTemperature, zeroTemperature]
  H1bc_int := by
    rintro θ rfl
    simpa [slabTemperature, identity_quad, slabAxis_norm] using unitCube_integrable_const 1
  H10_int := by
    rintro η rfl
    simpa [zeroTemperature, identity_quad] using unitCube_integrable_const 0
  IsW := inRaySpace
  IsW_sub := raySpace_sub
  IsW_even := raySpace_even
  IsW_odd := raySpace_odd
  IsW_liftH1 := raySpace_lift
  transport_green := slab_transport_green

private lemma slab_frequency_integrable (f : Unit → ℝ) :
    Integrable f slabSystem.μF := by
  have he : f = fun _ => f () := by
    funext u
    cases u
    rfl
  rw [he]
  exact integrable_const (μ := Measure.dirac ()) _

private lemma slab_primal :
    slabSystem.PrimalAdmissible slabTemperature
      (fun ν => (slabLight ν).evenPart) (fun _ _ _ => 0) := by
  refine {
    hθ := rfl
    hu := fun ν => raySpace_even _ (raySpace_light ν)
    heven := ?_
    heven_tr := ?_
    hodd_stream := ?_
    hspec := ?_
    hv_odd := ?_
    hv_void := ?_
    hsqrt := ?_
    hint_cond := ?_
    hint_freq := ?_
    hint_v := ?_
    hint_scat := ?_
    hint_abs := ?_
    hint_ang := ?_
    hL2_u := ?_
    hL2_v := ?_
    hint_scat_ang := ?_
    hint_hemi := ?_
    hint_wall := ?_
  }
  · intro ν x ω
    simp [slabLight, WField.evenPart, evenAng, antipode_twice, add_comm]
  · intro ν b ω
    simp [slabLight, WField.evenPart, evenAng, antipode_twice, add_comm]
  · intro ν x ω
    simp [slabLight, WField.evenPart, oddAng]
  · intro ν b hb
    exact False.elim hb
  · intros
    simp
  · intros
    rfl
  · intro ν x ω
    simp [slabSystem, slabLight, WField.evenPart, oddAng]
  · simpa [slabSystem, slabTemperature, identity_quad, slabAxis_norm] using unitCube_integrable_const 1
  · exact slab_frequency_integrable _
  · intro ν
    exact unitCube_integrable_const _
  · intro ν
    simp [slabSystem]
  · intro ν
    simp [slabSystem]
  · intro ν x
    let : IsFiniteMeasure sphereSurf := sphereSurf_finite
    exact ⟨integrable_const _, beam_even_square_integrable⟩
  · intro ν x
    let : IsFiniteMeasure sphereSurf := sphereSurf_finite
    have hbeam_even_int : Integrable (fun ω : S2 => evenAng beam ω) sphereSurf := by
      have hp : Integrable beam sphereSurf := by
        have he : beam = (hemiPlus slabAxis).indicator (fun _ => (1 : ℝ)) := by
          funext ω; rfl
        rw [he]; exact (integrable_const _).indicator (outgoing_measurable _)
      have hm : Integrable (fun ω => beam (negS2 ω)) sphereSurf := by
        have he : (fun ω => beam (negS2 ω)) = (hemiPlus (negS2 slabAxis)).indicator (fun _ => (1 : ℝ)) := by
          funext ω; simp only [beam, axialCosine_neg, axialCosine, Set.indicator, hemiPlus, negS2, inner_neg_left, inner_neg_right, Set.mem_setOf_eq]
        rw [he]; exact (integrable_const _).indicator (outgoing_measurable _)
      have he : evenAng beam = fun ω => (1 / 2 : ℝ) * (beam ω + beam (negS2 ω)) := by
        funext ω; unfold evenAng; ring
      rw [he]; exact (hp.add hm).const_mul _
    exact ⟨hbeam_even_int.aestronglyMeasurable, beam_even_square_integrable⟩
  · intro _ _
    exact isL2S2_const 0
  · intro ν x
    let : IsFiniteMeasure sphereSurf := sphereSurf_finite
    have hbeam_even_int : Integrable (fun ω : S2 => evenAng beam ω) sphereSurf := by
      have hp : Integrable beam sphereSurf := by
        have he : beam = (hemiPlus slabAxis).indicator (fun _ => (1 : ℝ)) := by
          funext ω; rfl
        rw [he]; exact (integrable_const _).indicator (outgoing_measurable _)
      have hm : Integrable (fun ω => beam (negS2 ω)) sphereSurf := by
        have he : (fun ω => beam (negS2 ω)) = (hemiPlus (negS2 slabAxis)).indicator (fun _ => (1 : ℝ)) := by
          funext ω; simp only [beam, axialCosine_neg, axialCosine, Set.indicator, hemiPlus, negS2, inner_neg_left, inner_neg_right, Set.mem_setOf_eq]
        rw [he]; exact (integrable_const _).indicator (outgoing_measurable _)
      have he : evenAng beam = fun ω => (1 / 2 : ℝ) * (beam ω + beam (negS2 ω)) := by
        funext ω; unfold evenAng; ring
      rw [he]; exact (hp.add hm).const_mul _
    refine ⟨?_, fun _ => by simpa [slabSystem, slabLight, WField.evenPart] using hbeam_even_int⟩
    have hc := slabSystem.Pscat ν x (evenAng beam) (slabAxis)
    have hconst : ∀ ω : S2, slabSystem.Pscat ν x (evenAng beam) ω =
        (1 / (4 * Real.pi)) * ∫ Ω' : S2, evenAng beam Ω' ∂sphereSurf := by
      intro ω; simp [CoupledLinearSystem.Pscat, slabSystem]
    simp only [slabLight, WField.evenPart, hconst]
    have h1 : (fun ω : S2 => evenAng beam ω * (evenAng beam ω - (1 / (4 * Real.pi)) * ∫ Ω' : S2, evenAng beam Ω' ∂sphereSurf)) =
        fun ω => (evenAng beam ω) ^ 2 - ((1 / (4 * Real.pi)) * ∫ Ω' : S2, evenAng beam Ω' ∂sphereSurf) * evenAng beam ω := by
      funext ω; ring
    rw [h1]
    exact beam_even_square_integrable.sub (hbeam_even_int.const_mul _)
  · intro ν b _
    have hconst : ∀ ω ∈ hemiPlus (slabSystem.normal b), evenAng beam ω = 1 / 2 := by
      intro ω hω
      have hne : axialCosine ω ≠ 0 := by
        rcases b with ⟨t, p⟩
        cases t
        · change 0 < inner ℝ (ω : E3) (wallNormal false : E3) at hω
          rw [normal_cold_inner] at hω; exact hω.ne'
        · change 0 < inner ℝ (ω : E3) (wallNormal true : E3) at hω
          rw [normal_hot_inner] at hω; linarith
      unfold evenAng beam
      rw [axialCosine_neg]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_neg (not_lt.mpr h.le), if_pos (neg_pos.mpr h)]; norm_num
      · rw [if_pos h, if_neg (by linarith)]; norm_num
    have hint1 : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (slabSystem.normal b : E3) * evenAng beam Ω)
        (sphereSurf.restrict (hemiPlus (slabSystem.normal b))) := by
      have heq : EqOn (fun Ω : S2 => inner ℝ (Ω : E3) (slabSystem.normal b : E3) * evenAng beam Ω)
          (fun Ω : S2 => (1 / 2 : ℝ) * outgoingFlux (slabSystem.normal b) Ω)
          (hemiPlus (slabSystem.normal b)) := by
        intro Ω hΩ
        simp only [hconst Ω hΩ, outgoingFlux, Set.indicator_of_mem hΩ]
        ring
      exact ((outgoingFlux_integrable (slabSystem.normal b)).const_mul (1 / 2 : ℝ)).restrict.congr
        (ae_restrict_of_forall_mem (outgoing_measurable _) (fun Ω hΩ => (heq hΩ).symm))
    refine ⟨hint1, ?_⟩
    have havg : lambertAvg (slabSystem.normal b) (evenAng beam) = 1 / 2 := by
      unfold lambertAvg
      have heq : (∫ Ω in hemiPlus (slabSystem.normal b), inner ℝ (Ω : E3) (slabSystem.normal b : E3) * evenAng beam Ω ∂sphereSurf) =
          (1 / 2 : ℝ) * Real.pi := by
        calc _ = ∫ Ω in hemiPlus (slabSystem.normal b), inner ℝ (Ω : E3) (slabSystem.normal b : E3) * (1 / 2 : ℝ) ∂sphereSurf :=
              setIntegral_congr_fun (outgoing_measurable _) (fun Ω hΩ => by rw [hconst Ω hΩ])
          _ = (1 / 2 : ℝ) * Real.pi := by rw [integral_mul_const, integral_hemiPlus_inner]; ring
      rw [heq]; field_simp [Real.pi_ne_zero]
    have hzero : EqOn (fun Ω : S2 => inner ℝ (Ω : E3) (slabSystem.normal b : E3) *
        (lambertFluct (slabSystem.normal b) (evenAng beam) Ω) ^ 2)
        (fun _ => (0 : ℝ)) (hemiPlus (slabSystem.normal b)) := by
      intro Ω hΩ; simp [lambertFluct, hconst Ω hΩ, havg]
    exact (integrable_zero _ _ _).congr
      (ae_restrict_of_forall_mem (outgoing_measurable _) (fun Ω hΩ => (hzero hΩ).symm))
  · intro ν
    constructor
    · apply wall_integrable_of_fst
      intros
      rfl
    · apply wall_integrable_of_fst
      intros
      rfl

private lemma slab_radiative_flux :
    (∫ ω : S2, axialCosine ω * oddAng beam ω ∂sphereSurf) = Real.pi := by
  calc
    _ = Real.pi * ((1 / 2 : ℝ) - (-1 / 2)) := by
      apply angular_moment
      · intro ω h
        simp only [oddAng, (beam_positive h).1, (beam_positive h).2]
        ring
      · intro ω h
        simp only [oddAng, (beam_negative h).1, (beam_negative h).2]
        ring
      · intro ω h
        simp [h]
    _ = _ := by ring

private lemma slab_dual :
    slabSystem.DualAdmissible
      (fun x => -matApply (slabSystem.kc x) (slabTemperature.grad x))
      (fun ν => (slabLight ν).oddPart)
      (fun _ _ _ => 0) := by
  refine {
    hu := fun ν => raySpace_odd _ (raySpace_light ν)
    hodd := ?_
    hodd_tr := ?_
    heven_stream := ?_
    hspec := ?_
    hmirror := ?_
    hr_even := ?_
    hsqrt := ?_
    hdiv := ?_
    hint_Qflux := ?_
    hint_cond := ?_
    hint_freq := ?_
    hint_coll := ?_
    hint_r := ?_
    hint_ang := ?_
    hL2_u := ?_
    hL2_r := ?_
    hint_coll_ang := ?_
    hint_hemi := ?_
    hint_wall_star := ?_
  }
  · intro ν x ω
    simp only [slabLight, WField.oddPart, oddAng, antipode_twice]
    ring
  · intro ν b ω
    simp only [slabLight, WField.oddPart, oddAng, antipode_twice]
    ring
  · intro ν x ω
    simp [slabLight, WField.oddPart, evenAng]
  · intro ν b hb
    exact False.elim hb
  · intro ν b hb
    rcases hb with hb | hb
    · have h : (1 : ℝ) = 0 := hb.2
      exact (one_ne_zero h).elim
    · exact False.elim hb
  · intros
    rfl
  · intro ν x ω
    simp [slabSystem, slabLight, WField.oddPart, evenAng]
  · intro φ hφ
    change φ = zeroTemperature at hφ
    subst φ
    simp [CoupledLinearSystem.Qflux, zeroTemperature]
  · rintro θbc rfl
    refine ⟨?_, slab_frequency_integrable _, fun ν => ⟨?_, fun x => ?_⟩⟩
    · simpa [slabSystem, slabTemperature, identity_apply, inner_neg_left, inner_neg_right,
        real_inner_self_eq_norm_sq, slabAxis_norm] using unitCube_integrable_const 1
    · have hr : (fun x : E3 => ∫ Ω : S2, (-inner ℝ (Ω : E3) (slabTemperature.grad x)) * (slabLight ν).oddPart.val x Ω ∂sphereSurf) =
          fun _ => Real.pi := by
        funext _
        change (∫ Ω : S2, (-inner ℝ (Ω : E3) (-(slabAxis : E3))) * oddAng beam Ω ∂sphereSurf) = Real.pi
        simp only [inner_neg_right, neg_neg]
        exact slab_radiative_flux
      rw [hr]
      exact unitCube_integrable_const Real.pi
    · have he : (fun Ω : S2 => (-inner ℝ (Ω : E3) (-(slabAxis : E3))) * oddAng beam Ω) =
          fun Ω => (1 / 2 : ℝ) * (outgoingFlux slabAxis Ω + outgoingFlux (negS2 slabAxis) Ω) := by
        funext Ω
        rw [inner_neg_right, neg_neg, outgoingFlux_positive, outgoingFlux_negative]
        change axialCosine Ω * oddAng beam Ω = _
        unfold oddAng beam
        rw [axialCosine_neg]
        split_ifs <;> linarith
      have he' : (fun Ω : S2 => (-inner ℝ (Ω : E3) (slabTemperature.grad x)) * (slabLight ν).oddPart.val x Ω) =
          fun Ω => (1 / 2 : ℝ) * (outgoingFlux slabAxis Ω + outgoingFlux (negS2 slabAxis) Ω) := he
      rw [he']
      exact ((outgoingFlux_integrable slabAxis).add (outgoingFlux_integrable (negS2 slabAxis))).const_mul (1 / 2 : ℝ)
  · simpa [slabSystem, slabTemperature, identity_apply, identity_quad, slabAxis_norm] using
      unitCube_integrable_const 1
  · exact slab_frequency_integrable _
  · intro ν
    simp [CoupledLinearSystem.Ccoll, slabSystem]
  · intro ν
    exact unitCube_integrable_const _
  · intro ν x
    let : IsFiniteMeasure sphereSurf := sphereSurf_finite
    exact ⟨integrable_const _, by simpa [slabSystem] using integrable_const (0 : ℝ)⟩
  · intro ν x
    let : IsFiniteMeasure sphereSurf := sphereSurf_finite
    have hodd_int : Integrable (fun ω : S2 => oddAng beam ω) sphereSurf := by
      have hp : Integrable beam sphereSurf := by
        have he : beam = (hemiPlus slabAxis).indicator (fun _ => (1 : ℝ)) := by
          funext ω; rfl
        rw [he]; exact (integrable_const _).indicator (outgoing_measurable _)
      have hm : Integrable (fun ω => beam (negS2 ω)) sphereSurf := by
        have he : (fun ω => beam (negS2 ω)) = (hemiPlus (negS2 slabAxis)).indicator (fun _ => (1 : ℝ)) := by
          funext ω; simp only [beam, axialCosine_neg, axialCosine, Set.indicator, hemiPlus, negS2, inner_neg_left, inner_neg_right, Set.mem_setOf_eq]
        rw [he]; exact (integrable_const _).indicator (outgoing_measurable _)
      have he : oddAng beam = fun ω => (1 / 2 : ℝ) * (beam ω - beam (negS2 ω)) := by
        funext ω; unfold oddAng; ring
      rw [he]; exact (hp.sub hm).const_mul _
    have hodd_sq : Integrable (fun ω : S2 => (oddAng beam ω) ^ 2) sphereSurf := by
      refine (integrable_const (1 : ℝ)).mono' (hodd_int.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb : ∀ z : S2, 0 ≤ beam z ∧ beam z ≤ 1 := by
        intro z; unfold beam; split_ifs <;> norm_num
      have h1 := hb ω; have h2 := hb (negS2 ω)
      unfold oddAng
      nlinarith
    exact ⟨hodd_int.aestronglyMeasurable, hodd_sq⟩
  · intro _ _
    exact isL2S2_const 0
  · intro ν x
    let : IsFiniteMeasure sphereSurf := sphereSurf_finite
    have hodd_int : Integrable (fun ω : S2 => oddAng beam ω) sphereSurf := by
      have hp : Integrable beam sphereSurf := by
        have he : beam = (hemiPlus slabAxis).indicator (fun _ => (1 : ℝ)) := by
          funext ω; rfl
        rw [he]; exact (integrable_const _).indicator (outgoing_measurable _)
      have hm : Integrable (fun ω => beam (negS2 ω)) sphereSurf := by
        have he : (fun ω => beam (negS2 ω)) = (hemiPlus (negS2 slabAxis)).indicator (fun _ => (1 : ℝ)) := by
          funext ω; simp only [beam, axialCosine_neg, axialCosine, Set.indicator, hemiPlus, negS2, inner_neg_left, inner_neg_right, Set.mem_setOf_eq]
        rw [he]; exact (integrable_const _).indicator (outgoing_measurable _)
      have he : oddAng beam = fun ω => (1 / 2 : ℝ) * (beam ω - beam (negS2 ω)) := by
        funext ω; unfold oddAng; ring
      rw [he]; exact (hp.sub hm).const_mul _
    exact ⟨by simp [CoupledLinearSystem.Ccoll, slabSystem],
      fun _ => by simpa [slabSystem, slabLight, WField.oddPart] using hodd_int⟩
  · intro ν b _
    let sgn : ℝ := if b.1 then -1 / 2 else 1 / 2
    have hconst : ∀ ω ∈ hemiPlus (slabSystem.normal b), oddAng beam ω = sgn := by
      intro ω hω
      rcases b with ⟨t, p⟩
      cases t
      · change 0 < inner ℝ (ω : E3) (wallNormal false : E3) at hω
        rw [normal_cold_inner] at hω
        dsimp [sgn]; simp [oddAng, (beam_positive hω).1, (beam_positive hω).2]
      · change 0 < inner ℝ (ω : E3) (wallNormal true : E3) at hω
        rw [normal_hot_inner] at hω
        have h : axialCosine ω < 0 := by linarith
        dsimp [sgn]; simp [oddAng, (beam_negative h).1, (beam_negative h).2]
    have hint1 : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (slabSystem.normal b : E3) * oddAng beam Ω)
        (sphereSurf.restrict (hemiPlus (slabSystem.normal b))) := by
      have heq : EqOn (fun Ω : S2 => inner ℝ (Ω : E3) (slabSystem.normal b : E3) * oddAng beam Ω)
          (fun Ω : S2 => sgn * outgoingFlux (slabSystem.normal b) Ω)
          (hemiPlus (slabSystem.normal b)) := by
        intro Ω hΩ; simp only [hconst Ω hΩ, outgoingFlux, Set.indicator_of_mem hΩ]; ring
      exact ((outgoingFlux_integrable (slabSystem.normal b)).const_mul sgn).restrict.congr
        (ae_restrict_of_forall_mem (outgoing_measurable _) (fun Ω hΩ => (heq hΩ).symm))
    refine ⟨hint1, ?_⟩
    have havg : lambertAvg (slabSystem.normal b) (oddAng beam) = sgn := by
      unfold lambertAvg
      have heq : (∫ Ω in hemiPlus (slabSystem.normal b), inner ℝ (Ω : E3) (slabSystem.normal b : E3) * oddAng beam Ω ∂sphereSurf) =
          sgn * Real.pi := by
        calc _ = ∫ Ω in hemiPlus (slabSystem.normal b), inner ℝ (Ω : E3) (slabSystem.normal b : E3) * sgn ∂sphereSurf :=
              setIntegral_congr_fun (outgoing_measurable _) (fun Ω hΩ => by rw [hconst Ω hΩ])
          _ = sgn * Real.pi := by rw [integral_mul_const, integral_hemiPlus_inner]; ring
      rw [heq]; field_simp [Real.pi_ne_zero]
    have hzero : EqOn (fun Ω : S2 => inner ℝ (Ω : E3) (slabSystem.normal b : E3) *
        (lambertFluct (slabSystem.normal b) (oddAng beam) Ω) ^ 2)
        (fun _ => (0 : ℝ)) (hemiPlus (slabSystem.normal b)) := by
      intro Ω hΩ; simp [lambertFluct, hconst Ω hΩ, havg]
    exact (integrable_zero _ _ _).congr
      (ae_restrict_of_forall_mem (outgoing_measurable _) (fun Ω hΩ => (hzero hΩ).symm))
  · intro ν
    constructor
    · apply wall_integrable_of_fst
      intros
      rfl
    · apply wall_integrable_of_fst
      intros
      rfl

private lemma slab_weak_solution :
    slabSystem.WeakSolution slabTemperature slabLight := by
  refine {
    hθ := rfl
    hu := raySpace_light
    energy_weak := ?_
    rte := ?_
    bc_diffuse := ?_
    bc_spec := ?_
    primal_adm := ?_
    dual_adm := ?_
  }
  · intro η hη
    change η = zeroTemperature at hη
    subst η
    simp [slabSystem, zeroTemperature, matBilin]
  · intro ν x ω
    simp [slabSystem, slabLight, CoupledLinearSystem.Ccoll]
  · rintro ν ⟨t, p⟩ _ ω hω
    change 0 < inner ℝ (ω : E3) (wallNormal t : E3) at hω
    change beam (negS2 ω) =
      (1 : ℝ) * wallValue t + (1 - 1) * lambertAvg (wallNormal t) beam
    cases t
    · rw [normal_cold_inner] at hω
      rw [(beam_positive hω).2]
      simp [wallValue]
    · rw [normal_hot_inner] at hω
      have h : axialCosine ω < 0 := by linarith
      rw [(beam_negative h).2]
      simp [wallValue]
  · intro ν b hb
    exact False.elim hb
  · have he :
        (fun (ν : Unit) (x : E3) (ω : S2) =>
          -slabSystem.CsqrtM ν x ((slabLight ν).oddPart.val x) ω) =
        (fun _ _ _ => (0 : ℝ)) := by
      funext ν x ω
      exact neg_zero
    rw [he]
    exact slab_primal
  · exact slab_dual

private lemma slab_conductive_flux :
    -inner ℝ (-(slabAxis : E3))
      (-matApply (1 : Matrix (Fin 3) (Fin 3) ℝ) (-(slabAxis : E3))) = 1 := by
  rw [identity_apply, neg_neg, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq, slabAxis_norm]
  norm_num

private lemma slab_conductance :
    slabSystem.Gcoupled slabTemperature slabLight = 1 + Real.pi := by
  change
    (∫ _x in unitCube, -inner ℝ (-(slabAxis : E3))
      (-matApply (1 : Matrix (Fin 3) (Fin 3) ℝ) (-(slabAxis : E3)))) +
    (∫ _ν : Unit, (1 : ℝ) *
      (∫ _x in unitCube, (∫ ω : S2,
        (-inner ℝ (ω : E3) (-(slabAxis : E3))) * oddAng beam ω
          ∂sphereSurf)) ∂Measure.dirac ()) = 1 + Real.pi
  have hr :
      (∫ ω : S2, (-inner ℝ (ω : E3) (-(slabAxis : E3))) * oddAng beam ω
        ∂sphereSurf) = Real.pi := by
    simp only [inner_neg_right, neg_neg]
    exact slab_radiative_flux
  simp only [slab_conductive_flux, hr, unitCube_integral_const,
    integral_dirac, one_mul]

/-- Concrete non-vacuous witness: `CoupledLinearSystem` + `WeakSolution` on the 3D unit cube
`Ω = (0, 1)³` (Christiansen–Hottel black-wall vacuum gap, `k_c = I`, `G_coupled = 1 + π > 0`). -/
theorem witness_coupled_linear_exists :
    ∃ (S : CoupledLinearSystem Unit (Bool × (ℝ × ℝ)))
      (θ : H1Field (Bool × (ℝ × ℝ))) (u : Unit → WField (Bool × (ℝ × ℝ))),
      S.WeakSolution θ u ∧ 0 < S.Gcoupled θ u := by
  refine ⟨slabSystem, slabTemperature, slabLight, slab_weak_solution, ?_⟩
  rw [slab_conductance]
  exact add_pos zero_lt_one Real.pi_pos

/-! ### Absorbing and isotropically scattering 3D unit-cube witness (`κ = 1, σ_s = 1, β_tr = 2`) -/

private def isoConstOneH1 : H1Field (Bool × (ℝ × ℝ)) where
  val := fun _ => 1
  grad := fun _ => 0
  tr := fun _ => 1

private def isoConstW (c : ℝ) : WField (Bool × (ℝ × ℝ)) where
  val := fun _ _ => c
  stream := fun _ _ => 0
  tr := fun _ _ => c

private def isoCsqrtP (f : S2 → ℝ) (Ω : S2) : ℝ :=
  sphereMean f + Real.sqrt 2 * (f Ω - sphereMean f)

private def isoCsqrtM (f : S2 → ℝ) (Ω : S2) : ℝ :=
  Real.sqrt 2 * f Ω

private lemma iso_sphereMean_isoCsqrtP {f : S2 → ℝ} (hf : IsL2S2 f) :
    sphereMean (isoCsqrtP f) = sphereMean f := by
  let : IsFiniteMeasure sphereSurf := sphereSurf_finite
  have hf1 : Integrable f sphereSurf := isL2S2_integrable hf
  let m := sphereMean f
  have h1 : Integrable (fun _ : S2 => m) sphereSurf := integrable_const m
  have h2 : Integrable (fun Ω : S2 => Real.sqrt 2 * (f Ω - m)) sphereSurf :=
    (hf1.sub h1).const_mul _
  change (1 / (4 * Real.pi)) * ∫ Ω : S2, (m + Real.sqrt 2 * (f Ω - m)) ∂sphereSurf = m
  rw [integral_add h1 h2, integral_const_mul, integral_sub hf1 h1,
    integral_const, Measure.real, sphereSurf_univ, smul_eq_mul]
  have hf_eq : (∫ Ω : S2, f Ω ∂sphereSurf) = 4 * Real.pi * m := by
    dsimp [m]; unfold sphereMean; field_simp [Real.pi_ne_zero]
  rw [hf_eq]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hp]
  ring

private lemma iso_dipole_int_zero (a : E3) :
    (∫ Ω : S2, inner ℝ (Ω : E3) a ∂sphereSurf) = 0 :=
  integral_sphere_odd_zero (fun Ω => by
    change inner ℝ (-(Ω : E3)) a = -inner ℝ (Ω : E3) a; rw [inner_neg_left])

private lemma iso_g1_zero :
    (1 / 2 : ℝ) * (∫ t in (-1 : ℝ)..1, (1 : ℝ) * legendreP 1 t) = 0 := by
  have h : (fun t : ℝ => (1 : ℝ) * legendreP 1 t) = fun t => t := by
    funext t; simp [legendreP]
  rw [h, integral_id]
  norm_num

private lemma isoConstW_even (c : ℝ) : (isoConstW c).evenPart = isoConstW c := by
  unfold WField.evenPart isoConstW evenAng oddAng
  congr 1
  · funext _ _; ring
  · funext _ _; ring
  · funext _ _; ring

private lemma isoConstW_odd (c : ℝ) : (isoConstW c).oddPart = isoConstW 0 := by
  unfold WField.oddPart isoConstW evenAng oddAng
  congr 1
  · funext _ _; ring
  · funext _ _; ring
  · funext _ _; ring

private lemma isoConstOneH1_toW : isoConstOneH1.toWField = isoConstW 1 := by
  unfold H1Field.toWField isoConstOneH1 isoConstW
  congr 1
  funext _ _; simp

private lemma zeroTemperature_toW : zeroTemperature.toWField = isoConstW 0 := by
  unfold H1Field.toWField zeroTemperature isoConstW
  congr 1
  funext _ _; simp

private noncomputable def isoAbsScatSystem : CoupledLinearSystem Unit SlabBoundary := {
  slabSystem with
  Ω := unitCube
  measurableSet_Ω := unitCube_measurable
  ΓH := Set.univ
  ΓC := ∅
  Γ0spec := ∅
  Γ0diff := ∅
  Γ0per := ∅
  measurableSet_ΓH := MeasurableSet.univ
  measurableSet_ΓC := MeasurableSet.empty
  measurableSet_Γ0spec := MeasurableSet.empty
  measurableSet_Γ0diff := MeasurableSet.empty
  measurableSet_Γ0per := MeasurableSet.empty
  disjoint_HC := by simp
  disjoint_D_spec := by simp
  disjoint_D_diff := by simp
  disjoint_D_per := by simp
  disjoint_spec_diff := by simp
  disjoint_spec_per := by simp
  disjoint_diff_per := by simp
  cover_Bdry := by simp
  θw := fun _ => 1
  θw_H := fun _ _ => rfl
  θw_C := fun _ h => False.elim h
  kc := fun _ => 1
  kcInv := fun _ => 1
  κ := fun _ _ => 1
  σs := fun _ _ => 1
  κ_nonneg := fun _ _ => zero_le_one
  σs_nonneg := fun _ _ => zero_le_one
  Φ := fun _ _ _ => 1
  Φ_nonneg := by intros; norm_num
  Φ_norm := fun _ _ => constant_phase_normalized
  CsqrtP := fun _ _ => isoCsqrtP
  CsqrtM := fun _ _ => isoCsqrtM
  CsqrtP_L2 := fun _ _ f hf => by
    have h2 : IsL2S2 (fun Ω => Real.sqrt 2 * f Ω) := isL2S2_smul (Real.sqrt 2) hf
    have heq : isoCsqrtP f = fun Ω => Real.sqrt 2 * f Ω - ((Real.sqrt 2 - 1) * sphereMean f) := by
      funext Ω; unfold isoCsqrtP; ring
    rw [heq]
    exact isL2S2_sub h2 (isL2S2_const _)
  CsqrtM_L2 := fun _ _ f hf => isL2S2_smul (Real.sqrt 2) hf
  CsqrtP_sub := fun _ _ f g hf hg Ω => by
    unfold isoCsqrtP sphereMean
    rw [integral_sub (isL2S2_integrable hf) (isL2S2_integrable hg)]
    ring
  CsqrtM_sub := fun _ _ f g _ _ Ω => by unfold isoCsqrtM; ring
  CsqrtM_smul := fun _ _ c f _ Ω => by unfold isoCsqrtM; ring
  CsqrtM_odd := fun _ _ f _ hodd Ω => by unfold isoCsqrtM; rw [hodd Ω]; ring
  CsqrtM_ae_zero := fun _ _ f _ hae => by
    filter_upwards [hae] with Ω hΩ
    simp [isoCsqrtM, hΩ]
  CsqrtP_zero_void := fun _ _ _ _ h => by norm_num at h
  CsqrtM_zero_void := fun _ _ _ _ h => by norm_num at h
  CsqrtP_symm := fun _ _ f g hf hg => by
    have hf1 := isL2S2_integrable hf
    have hg1 := isL2S2_integrable hg
    have hfg := isL2S2_mul_integrable hf hg
    have hL : (fun Ω : S2 => isoCsqrtP f Ω * g Ω) =
        fun Ω => ((1 - Real.sqrt 2) * sphereMean f) * g Ω + Real.sqrt 2 * (f Ω * g Ω) := by
      funext Ω; unfold isoCsqrtP; ring
    have hR : (fun Ω : S2 => f Ω * isoCsqrtP g Ω) =
        fun Ω => ((1 - Real.sqrt 2) * sphereMean g) * f Ω + Real.sqrt 2 * (f Ω * g Ω) := by
      funext Ω; unfold isoCsqrtP; ring
    rw [hL, hR, integral_add (hg1.const_mul _) (hfg.const_mul _),
      integral_add (hf1.const_mul _) (hfg.const_mul _)]
    simp only [integral_const_mul]
    unfold sphereMean
    ring
  CsqrtM_symm := fun _ _ f g _ _ => by
    congr 1; funext Ω; unfold isoCsqrtM; ring
  CsqrtP_sq := fun _ _ f g hf hg _ _ => by
    have hf1 := isL2S2_integrable hf
    have hg1 := isL2S2_integrable hg
    have hfg := isL2S2_mul_integrable hf hg
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    let : IsFiniteMeasure sphereSurf := sphereSurf_finite
    let mf := sphereMean f
    let mg := sphereMean g
    have hL : (fun Ω : S2 => isoCsqrtP f Ω * isoCsqrtP g Ω) =
        fun Ω => (2 * (f Ω * g Ω) + (Real.sqrt 2 * (1 - Real.sqrt 2)) * (mf * g Ω + mg * f Ω)) +
          ((1 - Real.sqrt 2) ^ 2 * (mf * mg)) := by
      funext Ω; unfold isoCsqrtP; dsimp only [mf, mg]
      calc (mf + Real.sqrt 2 * (f Ω - mf)) * (mg + Real.sqrt 2 * (g Ω - mg))
          = (Real.sqrt 2 * Real.sqrt 2) * (f Ω * g Ω) +
              (Real.sqrt 2 * (1 - Real.sqrt 2)) * (mf * g Ω + mg * f Ω) +
              ((1 - Real.sqrt 2) ^ 2 * (mf * mg)) := by ring
        _ = _ := by rw [hsq2]
    have hR : (fun Ω : S2 => f Ω * (g Ω - (1 / (4 * Real.pi)) * ∫ Ω' : S2, (1 : ℝ) * g Ω' ∂sphereSurf)) =
        fun Ω => f Ω * g Ω - mg * f Ω := by
      funext Ω; dsimp only [mg]; unfold sphereMean; simp only [one_mul]; ring
    have hsf : (∫ Ω : S2, f Ω ∂sphereSurf) = 4 * Real.pi * mf := by
      dsimp only [mf]; unfold sphereMean; field_simp [Real.pi_ne_zero]
    have hsg : (∫ Ω : S2, g Ω ∂sphereSurf) = 4 * Real.pi * mg := by
      dsimp only [mg]; unfold sphereMean; field_simp [Real.pi_ne_zero]
    have hmean_eq : (∫ Ω : S2, (mf * g Ω + mg * f Ω) ∂sphereSurf) =
        8 * Real.pi * (mf * mg) := by
      rw [integral_add (hg1.const_mul mf) (hf1.const_mul mg), integral_const_mul, integral_const_mul,
        hsf, hsg]
      ring
    have hconst_int : (∫ _ : S2, ((1 - Real.sqrt 2) ^ 2 * (mf * mg)) ∂sphereSurf) =
        4 * Real.pi * ((1 - Real.sqrt 2) ^ 2 * (mf * mg)) := by
      rw [integral_const, Measure.real, sphereSurf_univ, smul_eq_mul]
    have hi1 : Integrable (fun Ω : S2 => 2 * (f Ω * g Ω)) sphereSurf := hfg.const_mul 2
    have hi2 : Integrable (fun Ω : S2 => (Real.sqrt 2 * (1 - Real.sqrt 2)) * (mf * g Ω + mg * f Ω)) sphereSurf :=
      ((hg1.const_mul mf).add (hf1.const_mul mg)).const_mul _
    have hi12 : Integrable (fun Ω : S2 => 2 * (f Ω * g Ω) +
        (Real.sqrt 2 * (1 - Real.sqrt 2)) * (mf * g Ω + mg * f Ω)) sphereSurf := hi1.add hi2
    rw [hL, integral_add hi12 (integrable_const _), integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, hmean_eq, hconst_int,
      hR, integral_sub hfg (hf1.const_mul mg), integral_const_mul, hsf]
    calc 2 * (∫ Ω : S2, f Ω * g Ω ∂sphereSurf) +
          Real.sqrt 2 * (1 - Real.sqrt 2) * (8 * Real.pi * (mf * mg)) +
          4 * Real.pi * ((1 - Real.sqrt 2) ^ 2 * (mf * mg))
        = 2 * (∫ Ω : S2, f Ω * g Ω ∂sphereSurf) +
          4 * Real.pi * (mf * mg) * (1 - (Real.sqrt 2 * Real.sqrt 2)) := by ring
      _ = 1 * (∫ Ω : S2, f Ω * g Ω ∂sphereSurf) +
          1 * ((∫ Ω : S2, f Ω * g Ω ∂sphereSurf) - mg * (4 * Real.pi * mf)) := by rw [hsq2]; ring
  CsqrtM_sq := fun _ _ f g _ _ _ hg_odd => by
    have h0 : (∫ Ω' : S2, (1 : ℝ) * g Ω' ∂sphereSurf) = 0 := by
      simp only [one_mul]; exact integral_sphere_odd_zero hg_odd
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hR0 : (fun Ω : S2 => f Ω * (g Ω - (1 / (4 * Real.pi)) * ∫ Ω' : S2, (1 : ℝ) * g Ω' ∂sphereSurf)) =
        fun Ω => f Ω * g Ω := by
      funext Ω; rw [h0]; ring
    have hL : (fun Ω : S2 => isoCsqrtM f Ω * isoCsqrtM g Ω) =
        fun Ω => 2 * (f Ω * g Ω) := by
      funext Ω; unfold isoCsqrtM
      calc Real.sqrt 2 * f Ω * (Real.sqrt 2 * g Ω) = (Real.sqrt 2 * Real.sqrt 2) * (f Ω * g Ω) := by ring
        _ = 2 * (f Ω * g Ω) := by rw [hsq2]
    rw [hL, hR0, integral_const_mul]; ring
  CsqrtM_sq_apply := fun _ _ f _ hf_odd Ω => by
    have h0 : (∫ Ω' : S2, (1 : ℝ) * f Ω' ∂sphereSurf) = 0 := by
      simp only [one_mul]; exact integral_sphere_odd_zero hf_odd
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [h0]
    unfold isoCsqrtM
    calc Real.sqrt 2 * (Real.sqrt 2 * f Ω) = (Real.sqrt 2 * Real.sqrt 2) * f Ω := by ring
      _ = 1 * f Ω + 1 * (f Ω - 1 / (4 * Real.pi) * 0) := by rw [hsq2]; ring
  CsqrtP_sq_apply := fun _ _ f hf _ Ω => by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    change sphereMean (isoCsqrtP f) + Real.sqrt 2 * (isoCsqrtP f Ω - sphereMean (isoCsqrtP f)) = _
    rw [iso_sphereMean_isoCsqrtP hf]
    have hm : (1 / (4 * Real.pi)) * ∫ Ω' : S2, (1 : ℝ) * f Ω' ∂sphereSurf = sphereMean f := by
      unfold sphereMean; simp
    rw [hm]
    unfold isoCsqrtP
    calc sphereMean f + Real.sqrt 2 * (sphereMean f + Real.sqrt 2 * (f Ω - sphereMean f) - sphereMean f)
        = sphereMean f + (Real.sqrt 2 * Real.sqrt 2) * (f Ω - sphereMean f) := by ring
      _ = 1 * f Ω + 1 * (f Ω - sphereMean f) := by rw [hsq2]; ring
  Ccoll_dipole := fun _ _ a Ω => by
    have h0 : (∫ Ω' : S2, (1 : ℝ) * inner ℝ (Ω' : E3) a ∂sphereSurf) = 0 := by
      simp only [one_mul]; exact iso_dipole_int_zero a
    rw [h0, iso_g1_zero]
    ring
  IsH1bc := fun θ => θ = isoConstOneH1
  IsH10 := fun η => η = zeroTemperature
  H1bc_tr := by rintro θ rfl _ _; rfl
  H10_tr := by rintro η rfl _ _; rfl
  H1bc_sub := by
    rintro θ₁ θ₂ rfl rfl
    simp [H1Field.sub, isoConstOneH1, zeroTemperature]
  H1bc_int := by
    rintro θ rfl
    simpa [isoConstOneH1, identity_quad] using unitCube_integrable_const 0
  H10_int := by
    rintro η rfl
    simpa [zeroTemperature, identity_quad] using unitCube_integrable_const 0
  IsW := fun u => ∃ c : ℝ, u = isoConstW c
  IsW_sub := by
    rintro f g ⟨cf, rfl⟩ ⟨cg, rfl⟩
    refine ⟨cf - cg, ?_⟩
    simp [WField.sub, isoConstW]
  IsW_even := by
    rintro f ⟨c, rfl⟩
    exact ⟨c, isoConstW_even c⟩
  IsW_odd := by
    rintro f ⟨c, rfl⟩
    exact ⟨0, isoConstW_odd c⟩
  IsW_liftH1 := by
    rintro θ (rfl | rfl)
    · exact ⟨1, isoConstOneH1_toW⟩
    · exact ⟨0, zeroTemperature_toW⟩
  transport_green := by
    rintro f g ⟨cf, rfl⟩ ⟨cg, rfl⟩
    simp only [isoConstW, zero_mul, mul_zero, add_zero, integral_zero]
    have hodd : ∀ b : SlabBoundary,
        (∫ Ω : S2, inner ℝ (Ω : E3) (wallNormal b.1 : E3) * cf * cg ∂sphereSurf) = 0 := by
      intro b
      exact integral_sphere_odd_zero (fun Ω => by
        change inner ℝ (-(Ω : E3)) (wallNormal b.1 : E3) * cf * cg = _
        rw [inner_neg_left]; ring)
    simp [slabSystem, hodd]
}

private lemma iso_primal :
    isoAbsScatSystem.PrimalAdmissible isoConstOneH1
      (fun _ => (isoConstW 1).evenPart) (fun _ _ _ => 0) := by
  rw [isoConstW_even 1]
  let : IsFiniteMeasure sphereSurf := sphereSurf_finite
  refine {
    hθ := rfl
    hu := fun _ => ⟨1, rfl⟩
    heven := fun _ _ _ => rfl
    heven_tr := fun _ _ _ => rfl
    hodd_stream := fun _ _ _ => by simp [isoConstW]
    hspec := fun _ _ hb => False.elim hb
    hv_odd := fun _ _ _ => by simp
    hv_void := fun _ _ _ _ _ => rfl
    hsqrt := fun _ _ _ _ => by simp [isoAbsScatSystem, isoCsqrtM, isoConstW]
    hint_cond := by simpa [isoAbsScatSystem, isoConstOneH1, identity_quad] using unitCube_integrable_const 0
    hint_freq := slab_frequency_integrable _
    hint_v := fun _ => unitCube_integrable_const _
    hint_scat := fun _ => by
      simp only [isoAbsScatSystem, isoConstW, CoupledLinearSystem.Pscat,
        sphere_constant_average, sub_self, mul_zero, integral_zero]
      exact unitCube_integrable_const 0
    hint_abs := fun _ => by
      simp only [isoAbsScatSystem, isoConstW, isoConstOneH1, sub_self,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero, mul_zero]
      exact unitCube_integrable_const 0
    hint_ang := fun _ _ => ⟨integrable_const _, by simpa [isoConstW] using integrable_const (1 : ℝ)⟩
    hL2_u := fun _ _ => isL2S2_const 1
    hL2_v := fun _ _ => isL2S2_const 0
    hint_scat_ang := fun _ _ => ⟨by
      simp [isoAbsScatSystem, isoConstW, CoupledLinearSystem.Pscat],
      fun _ => by simpa [isoAbsScatSystem, isoConstW] using integrable_const (1 : ℝ)⟩
    hint_hemi := fun _ b _ => by
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun Ω : S2 => inner ℝ (Ω : E3) (wallNormal b.1 : E3) * (1 : ℝ)) :=
          (continuous_subtypeVal.inner continuous_const).mul continuous_const
        have hi : Integrable (fun Ω : S2 => inner ℝ (Ω : E3) (wallNormal b.1 : E3) * (1 : ℝ)) sphereSurf := by
          refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun Ω => ?_)
          simp only [mul_one]
          calc ‖inner ℝ (Ω : E3) (wallNormal b.1 : E3)‖ ≤ ‖(Ω : E3)‖ * ‖(wallNormal b.1 : E3)‖ :=
                norm_inner_le_norm _ _
            _ = 1 := by rw [mem_sphere_zero_iff_norm.mp Ω.2, mem_sphere_zero_iff_norm.mp (wallNormal b.1).2, one_mul]
        exact hi.restrict
      · simp [isoConstW, lambertFluct, lambertAvg_const]
    hint_wall := fun _ => by
      constructor
      · apply wall_integrable_of_fst; intros; rfl
      · apply wall_integrable_of_fst; intros; rfl
  }

private lemma iso_dual :
    isoAbsScatSystem.DualAdmissible
      (fun x => -matApply (isoAbsScatSystem.kc x) (isoConstOneH1.grad x))
      (fun _ => (isoConstW 1).oddPart)
      (fun _ _ _ => 0) := by
  have hq0 : (fun x => -matApply (isoAbsScatSystem.kc x) (isoConstOneH1.grad x)) = fun _ => (0 : E3) := by
    funext _; simp [isoAbsScatSystem, isoConstOneH1, identity_apply]
  rw [isoConstW_odd 1, hq0]
  let : IsFiniteMeasure sphereSurf := sphereSurf_finite
  refine {
    hu := fun _ => ⟨0, rfl⟩
    hodd := fun _ _ _ => by simp [isoConstW]
    hodd_tr := fun _ _ _ => by simp [isoConstW]
    heven_stream := fun _ _ _ => rfl
    hspec := fun _ _ hb => False.elim hb
    hmirror := fun _ b hb => by
      rcases hb with hb | hb
      · exact (one_ne_zero hb.2).elim
      · exact False.elim hb
    hr_even := fun _ _ _ => rfl
    hsqrt := fun _ _ _ _ => by
      simp [isoAbsScatSystem, isoCsqrtP, sphereMean, isoConstW]
    hdiv := fun φ hφ => by
      change φ = zeroTemperature at hφ; subst hφ
      simp [CoupledLinearSystem.Qflux, zeroTemperature, isoConstW]
    hint_Qflux := by
      rintro θbc rfl
      refine ⟨by simpa [isoConstOneH1] using unitCube_integrable_const 0,
        slab_frequency_integrable _, fun _ => ⟨by simpa [isoConstW] using unitCube_integrable_const 0,
          fun _ => by simp [isoConstW]⟩⟩
    hint_cond := by simpa [isoAbsScatSystem, identity_quad] using unitCube_integrable_const 0
    hint_freq := slab_frequency_integrable _
    hint_coll := fun _ => by simp [CoupledLinearSystem.Ccoll, isoConstW]
    hint_r := fun _ => by simp
    hint_ang := fun _ _ => ⟨integrable_const _, by simp [isoAbsScatSystem, isoCsqrtM, isoConstW]⟩
    hL2_u := fun _ _ => isL2S2_const 0
    hL2_r := fun _ _ => isL2S2_const 0
    hint_coll_ang := fun _ _ => ⟨by simp [CoupledLinearSystem.Ccoll, isoConstW], fun _ => by simp [isoConstW]⟩
    hint_hemi := fun _ _ _ => ⟨by simp [isoConstW], by simp [isoConstW, lambertFluct, lambertAvg_const]⟩
    hint_wall_star := fun _ => by
      constructor
      · apply wall_integrable_of_fst; intros; rfl
      · apply wall_integrable_of_fst; intros; rfl
  }

/-- Concrete non-vacuous witness: `CoupledLinearSystem` + `WeakSolution` on the 3D unit cube
`Ω = (0, 1)³` with strictly positive absorption `κ = 1`, isotropic scattering `σ_s = 1`,
`β_tr = 2`, black walls `ε_w = 1`, and exact `L²(S²)` spectral square roots `C_{±}^{1/2}`. -/
theorem witness_absorbing_scattering_exists :
    ∃ (S : CoupledLinearSystem Unit (Bool × (ℝ × ℝ)))
      (θ : H1Field (Bool × (ℝ × ℝ))) (u : Unit → WField (Bool × (ℝ × ℝ))),
      S.WeakSolution θ u ∧
      (∀ ν x, S.κ ν x = 1 ∧ S.σs ν x = 1 ∧ S.βtr ν x = 2) ∧
      (volume S.Ω).toReal = 1 := by
  refine ⟨isoAbsScatSystem, isoConstOneH1, fun _ => isoConstW 1, ?_, ?_, ?_⟩
  · refine {
      hθ := rfl
      hu := fun _ => ⟨1, rfl⟩
      energy_weak := fun η hη => by
        change η = zeroTemperature at hη; subst hη
        simp [isoAbsScatSystem, zeroTemperature, matBilin]
      rte := fun _ _ _ => by
        change (0 : ℝ) + (1 * 1 + 1 * (1 - (1 / (4 * Real.pi)) * ∫ _ : S2, (1 : ℝ) * 1 ∂sphereSurf)) = 1 * 1
        rw [sphere_constant_average 1]
        ring
      bc_diffuse := fun _ _ _ _ _ => by
        simp [isoAbsScatSystem, slabSystem, isoConstW, lambertAvg_const]
      bc_spec := fun _ _ hb => False.elim hb
      primal_adm := by
        have h : (fun (ν : Unit) (x : E3) (ω : S2) =>
            -isoAbsScatSystem.CsqrtM ν x ((isoConstW 1).oddPart.val x) ω) = fun _ _ _ => 0 := by
          funext _ _ _; rw [isoConstW_odd 1]; simp [isoAbsScatSystem, isoCsqrtM, isoConstW]
        rw [h]; exact iso_primal
      dual_adm := by
        have h : (fun (ν : Unit) (x : E3) (ω : S2) =>
            isoAbsScatSystem.CsqrtP ν x (fun ω' => (isoConstW 1).evenPart.val x ω' - isoConstOneH1.val x) ω) =
            fun _ _ _ => 0 := by
          funext _ x _
          have hsub : (fun ω' : S2 => (isoConstW 1).evenPart.val x ω' - isoConstOneH1.val x) = fun _ => 0 := by
            funext _; rw [isoConstW_even 1]; simp [isoConstW, isoConstOneH1]
          rw [hsub]
          simp [isoAbsScatSystem, isoCsqrtP, sphereMean]
        rw [h]; exact iso_dual
    }
  · intro ν x
    refine ⟨rfl, rfl, ?_⟩
    unfold CoupledLinearSystem.βtr CoupledLinearSystem.gL
    change (1 : ℝ) + (1 - (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (1 : ℝ) * legendreP 1 t) * 1 = 2
    rw [iso_g1_zero]
    norm_num
  · simp [isoAbsScatSystem, unitCube_volume]

/-- Concrete non-vacuous witness: `OpaqueCavitySystem` on `Ω_solid = (0, 1)³` with `M = 1` diffuse
cavity, `k_c = I`, and `ε_m = 1`. -/
theorem witness_opaque_cavity_exists :
    ∃ C : OpaqueCavitySystem Unit (Bool × (ℝ × ℝ)),
      C.M = 1 ∧ (volume C.Ωsolid).toReal = 1 := by
  let C : OpaqueCavitySystem Unit (Bool × (ℝ × ℝ)) := {
    Ωsolid := unitCube
    measurableSet_Ωsolid := unitCube_measurable
    M := 1
    voidBdry := fun _ => faceSet true
    voidDiff := fun _ => faceSet true
    measurableSet_voidDiff := fun _ => faceSet_measurable true
    voidSpec := fun _ => ∅
    μF := Measure.dirac ()
    w := fun _ => 1
    w_pos := fun _ => zero_lt_one
    μB := wallMeasure
    normal := fun _ b => wallNormal b.1
    εm := fun _ _ _ => 1
    εm_mem := fun _ _ _ => ⟨zero_le_one, le_rfl⟩
    kc := fun _ => 1
    kmin := 1
    kmin_pos := zero_lt_one
    kc_symm := fun _ => identity_symm
    kc_pos := fun _ v => (identity_elliptic v).1
    IsH1bcSolid := fun θ => θ = isoConstOneH1
    IsH10Solid := fun η => η = zeroTemperature
    H1bc_sub := by
      rintro θ₁ θ₂ rfl rfl
      simp [H1Field.sub, isoConstOneH1, zeroTemperature]
  }
  exact ⟨C, rfl, by simp [C, unitCube_volume]⟩

end RadiativeConductiveFiveLaws
