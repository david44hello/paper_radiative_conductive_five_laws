<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All 18 formalized statements covering Master Lemma 0 and Theorems 1–5 of version 1 of the paper are proved in Lean 4 with zero custom Lean axioms: 5 are unconditional (proved from Mathlib alone) and 13 take cited analytical PDE/variational results or steps of this paper's own proof as explicit typed hypotheses (summarized below; numerical benchmarks and 328 NASA measurements in Section 8 are outside Lean scope).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof compiles under Lean's kernel with no `sorry` and no custom axioms | passed |
| nanoda | An independent proof checker re-checked the exported proofs of the 18 compared theorems and everything they depend on | passed |
| Comparator | The theorems that are proved are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_radiative_conductive_five_laws/
<!-- LIVE-LINKS-END -->

# Near Equilibrium, Conduction and Radiation Together Carry at Least Their Sum and at Most Rosseland's Limit, in 3D at Every Optical Depth — Lean 4 Formalization

Theorem numbers as in version 1 of the paper.

Paper (version 1): https://doi.org/10.5281/zenodo.25765025 (also linked on the [front page of this repository](https://github.com/david44hello/paper_radiative_conductive_five_laws)).

## Scope and Coverage

This directory contains **18 compared Lean 4 statements** covering Master Lemma 0 and Theorems 1–5 of version 1 of the paper, together with **16 concrete spherical-measure and `L²(S²)` lemmas** (`SphereAux.lean`) and **6 compiled non-vacuity witnesses** (`Witnesses.lean`), including both a vacuum-gap 3D Christiansen–Hottel weak solution (`G_coupled = 1 + π > 0`) and an isothermal equilibrium solution in an absorbing, isotropically scattering 3D unit cube (`κ = 1, σ_s = 1, β_tr = 2`, `volume Ω = 1`; no cold wall, `θ ≡ 1`, `G_coupled = 0`), plus witnesses for `OpaqueCavitySystem`, `PeriodicCellSystem`, `NonlinearCoupledSystem`, and the `N = 1` MLI resistor network (both weak-solution witnesses use a one-element `H¹` class and zero test space, establishing structural consistency rather than PDE existence in full `H¹`).

- **Unconditional results (5 of 18 compared declarations + all 16 spherical-measure / `L²(S²)` lemmas + all 6 witnesses):** `security_sphere_shell_energy`, `thm2c_water_filling_opacifier`, `thm3b_graded_extinction_floor` (for `C¹` `T` and continuous positive `β_tr > 0` on `[0, L]`), `thm4a_mli_anderson_duffin`, `thm4b_mli_nonlinear_and_telescoping`.
- **Conditional results (13 of 18 compared declarations, zero custom Lean axioms):** `master_lemma_primal`, `master_lemma_dual`, `thm1a_universal_3d_sandwich`, `thm1b_slab_enclosure`, `thm1b_mirror_and_noncommuting_limits`, `thm2a_periodic_composite_and_hs`, `thm2b_void_saturation_and_security_sphere`, `thm2c_spectral_window_shunting`, `thm3a_albedo_monotonicity`, `thm4c_mli_jensen_and_crossover`, `thm5a_nonlinear_weighted_superadditivity`, `thm5b_prism_eddington_ceiling`, `thm5c_photon_entropy_production`.
- **Not formalized in Lean (or narrower than the printed paper):**
  - Section 8 (numerical 1D/3D RTE solver benchmarks and comparison against 328 NASA measurements: 313 data points on ceramic tile insulation and 15 on cryogenic multilayer insulation) and the Remark after Theorem 3.
  - Specific steps of the paper's own proofs passed as typed hypotheses rather than derived from first-principles PDEs in Lean (see "Cited Inputs and Assumed Paper Steps" below and the exact signatures in `RegistryChallenge.lean`).
  - Scope differences relative to the printed prose: `CoupledLinearSystem` requires the square-root identities at every direction on `L²(S²)`, so Master Lemma 0 and Theorems 1(a), 2(b)(i), and 3(a) cover only phase functions that are square-integrable in `μ` wherever `σ_s > 0` (covering isotropic, Rayleigh, and bounded phase functions, while excluding unbounded `L¹ \ L²` phase functions); Master Lemma 0(1) establishes uniqueness of `∇θ`, `v`, and `u⁺` modulo the a.e. nullspace `N_0` (without `θ` itself unique, `κ h = 0`, or the trajectory criterion), and Lemma 0(2) does not prove `G_coupled > 0`; Theorem 1(a) proves the lower bound including voids, assumes `β_tr > 0` on `Ω`, nonemptiness, and LTE/Tonelli integrability for the upper Rosseland bound (which excludes media where `∫ w_ν/β_tr dν = ∞` on part of `Ω` alongside a trial with nonzero gradient there), and states equality as simultaneous attainment rather than the strictness criterion; Theorem 1(b) omits `β_S ≤ 2β` and `G_{rad,eq} = 0` at mirror walls; Theorem 2(a) omits uniqueness of `∇w_c = ∇w_R` a.e. and strict inequality; Theorem 2(b)(i) bounds `G_coupled` by the solid-only Rosseland energy of each admissible trial without proving that an admissible trial exists (`G_∞ < ∞`), and Theorem 2(b)(ii) proves the `T_0`-uniform void ceiling for every trial that is constant on each cavity, again without proving that one exists and without stating `J_P^{cav}` minimization as a separate conclusion; Theorem 3(a) omits the value at `ω_0 = 1`, strict inequality, the nonlinear `α = 3` case, and the fixed-`β_tr` conductance inequality (proving a scalar criterion instead); Theorem 3(b) restricts to `C¹` `T` and continuous positive `β_tr > 0` on `[0, L]` (excluding discontinuous/measurable layered profiles and the `T_C = 0` optimal profile where `β^*(L) = 0`), and its inverse realization proves `x(T_H) = 0`, `x(T_C) = L`, strict monotonicity, and the ODE derivative without separately stating `∫ β^* = τ_0`; Theorem 4(c) defines the gray-shield conductance by its closed form and omits the total-conductance clause; Theorem 5(a) omits the `liminf` bound on `Q_NL` and the `α = 3` linear reduction and Rosseland ceiling; Theorem 5(b) omits the Rosseland equality identification and `T_C = 0` limits; Theorem 5(c) proves `0 ≤ wallEntropyProd` without stating the 3-term wall identity separately.

## Main Results

| Paper claim | Lean declaration | File | Kind |
| --- | --- | --- | --- |
| Master Lemma 0(1) | `RadiativeConductiveFiveLaws.master_lemma_primal` | `Proofs/MasterLemma.lean` | conditional (`CoupledLinearSystem` `L²(S²)` pointwise square-root/Green/H¹ fields, weak solution with primal/dual admissibility, cross-term integrability) |
| Master Lemma 0(2) | `RadiativeConductiveFiveLaws.master_lemma_dual` | `Proofs/MasterLemma.lean` | conditional (`CoupledLinearSystem` fields, weak solution with primal/dual admissibility, dual cross-term integrability) |
| Theorem 1(a) | `RadiativeConductiveFiveLaws.thm1a_universal_3d_sandwich` | `Proofs/Thm1Bridge.lean` | conditional (Master Lemma 0 hypotheses and lower boundedness of the two energy sets; upper bound also assumes `β_tr > 0` on `Ω`, nonemptiness, and LTE/Tonelli integrability) |
| Theorem 1(b) enclosure | `RadiativeConductiveFiveLaws.thm1b_slab_enclosure` | `Proofs/Thm1Bridge.lean` | conditional (assumes 1D primal `P₁`, dual `P₁`, and streaming-kernel variational bounds on `k_eff`) |
| Theorem 1(b) limits | `RadiativeConductiveFiveLaws.thm1b_mirror_and_noncommuting_limits` | `Proofs/Thm1Bridge.lean` | conditional (assumes the two-sided mirror-wall enclosure `hbounds` for `k_eff`) |
| Theorem 2(a) | `RadiativeConductiveFiveLaws.thm2a_periodic_composite_and_hs` | `Proofs/Thm2aComposite.lean` | conditional (abstract nonnegative `EradCell`, LTE trial value, all six symmetric-tensor realizations, `kcell ≤ khomRoss` and Hashin–Shtrikman 1962 upper bound) |
| Theorem 2(b) shell | `RadiativeConductiveFiveLaws.security_sphere_shell_energy` | `Proofs/Thm2bVoids.lean` | unconditional (integral of `‖securityShellGrad‖²` over the shell) |
| Theorem 2(b) voids | `RadiativeConductiveFiveLaws.thm2b_void_saturation_and_security_sphere` | `Proofs/Thm2bVoids.lean` | conditional ((i) primal bound + void-safe LTE integrability; (ii) flux balance for `G_op` + weak flux continuity + cavity Green for cavity-constant `ξ` and `u⁺` + diffuse BC; (iii) glued trial-function bound on `k_eff`) |
| Theorem 2(c)(i) | `RadiativeConductiveFiveLaws.thm2c_spectral_window_shunting` | `Proofs/Thm2cSpectral.lean` | conditional (assumes dual streaming-kernel inequality across frequency space) |
| Theorem 2(c)(ii) | `RadiativeConductiveFiveLaws.thm2c_water_filling_opacifier` | `Proofs/Thm2cSpectral.lean` | unconditional |
| Theorem 3(a) | `RadiativeConductiveFiveLaws.thm3a_albedo_monotonicity` | `Proofs/Thm3Scattering.lean` | conditional (scalar eigenvalue & Rayleigh clauses unconditional; 3D inequality assumes that `G_1` is attained and `G_2` is a lower bound of the primal functional, `L²(S²)` Funk–Hecke parity signs, and measurable `L²_-(S²)` Lax–Milgram inversion) |
| Theorem 3(b) | `RadiativeConductiveFiveLaws.thm3b_graded_extinction_floor` | `Proofs/Thm3Scattering.lean` | unconditional (for `C¹` `T` and continuous `β_tr > 0` on `[0, L]`) |
| Theorem 4(a) | `RadiativeConductiveFiveLaws.thm4a_mli_anderson_duffin` | `Proofs/Thm4MLI.lean` | unconditional |
| Theorem 4(b) | `RadiativeConductiveFiveLaws.thm4b_mli_nonlinear_and_telescoping` | `Proofs/Thm4MLI.lean` | unconditional |
| Theorem 4(c) | `RadiativeConductiveFiveLaws.thm4c_mli_jensen_and_crossover` | `Proofs/Thm4MLI.lean` | conditional (Jensen bound unconditional; crossover clauses assume continuum streaming lower bound and `κ = 0` upper bound, respectively) |
| Theorem 5(a) | `RadiativeConductiveFiveLaws.thm5a_nonlinear_weighted_superadditivity` | `Proofs/Thm5Nonlinear.lean` | conditional (assumes `T_C ≤ T ≤ T_H`, energy identity, conductive and radiative lower bounds, and normalized comparison sandwich in clause 5) |
| Theorem 5(b) | `RadiativeConductiveFiveLaws.thm5b_prism_eddington_ceiling` | `Proofs/Thm5Nonlinear.lean` | conditional (assumes integrated Eddington momentum/conduction balance, finite spectral integral, and one-sided intensity comparison bounds) |
| Theorem 5(c) | `RadiativeConductiveFiveLaws.thm5c_photon_entropy_production` | `Proofs/Thm5Nonlinear.lean` | conditional (concavity, pointwise bulk signs for `T` and `I_ν` in the comparison range, and `0 ≤ wallEntropyProd` with diffuse wall law unconditional; log floor assumes 4-term balance, `S_cond ≥ ln²(T_H/T_C) G_cond`, and signs of the three integrated radiative totals) |

## Cited Inputs and Assumed Paper Steps

The conditional statements pass both cited analytical results and selected steps of this paper's own proofs explicitly as typed hypotheses (zero custom Lean axioms):

**Cited analytical inputs:**
- **Linear elliptic Sobolev spaces and weak formulations:** L. C. Evans, *Partial Differential Equations* (2nd ed., AMS, 2010).
- **Transport trace spaces and Green's identity:** M. Cessenat, *Théorèmes de trace $L^p$ pour des espaces de fonctions de la neutronique* (C. R. Acad. Sci. Paris, 1984); H. Egger and M. Schlottbom, *A mixed variational framework for the radiative transfer equation* (Math. Models Methods Appl. Sci., 2012).
- **Spherical harmonics and `L²(S²)` Funk–Hecke spectral calculus:** C. Müller, *Spherical Harmonics* (Springer, 1966). Because Lean states the collision square-root identities pointwise in direction on `L²(S²)`, `CoupledLinearSystem` covers only phase functions that are square-integrable in `μ` wherever `σ_s > 0`.
- **Existence and comparison bounds for radiative–conductive transfer:** A weak solution is assumed to exist in Lemma 0 / Theorem 1(a), `T_C ≤ T ≤ T_H` is assumed in Theorem 5(a), and `I_ν ≤ n_ν² B_ν(T_H)` at the hot end and `I_ν ≥ n_ν² B_ν(T_C)` at the cold end are assumed in Theorem 5(b); A. A. Amosov (2017; 2021 for the time-dependent problem) establishes such results under structural conditions.
- **Pure-elliptic Hashin–Shtrikman upper bound:** Z. Hashin and S. Shtrikman (J. Appl. Phys., 1962).

**Steps of this paper's own proofs passed as typed hypotheses:**
- Primal and dual admissibility (`primal_adm`, `dual_adm`) inside `WeakSolution` (Master Lemma 0, Theorem 1(a)), and lower boundedness of the two energy sets (`hcond_bdd`, `hrad_bdd`) in Theorem 1(a);
- 1D `P₁` and streaming-kernel variational reductions (`hprimal_p1`, `hdual_p1`, `hdual_stream`) in Theorem 1(b) and the mirror-wall enclosure (`hbounds`) in Theorem 1(b) limits;
- LTE trial evaluation (`lte_trial`), symmetric-tensor realizations of all six forms (`hQuadCond`, `hQuadRad`, `hQuadRoss`, `hQuadCell`, `hQuadRadEq`, `hQuadW`), and `kcell ≤ khomRoss` in Theorem 2(a);
- The primal minimum principle as hypotheses `hprimal_lin` in Theorem 2(b)(i) and `hG1`, `hG2` in Theorem 3(a);
- Opaque-cavity flux balance (`hGop_flux`), cavity Green identity (`hcav_green_zero`), and glued security-sphere trial bound on `k_eff` in Theorem 2(b);
- Dual streaming-kernel frequency inequality (`hdual`) in Theorem 2(c)(i);
- `L²(S²)` operator parity signs (`hP_even_psd`, `hP_odd_nsd`) and measurable `L²_-(S²)` Lax–Milgram inversion (`hC2_surj`) in Theorem 3(a);
- Continuum streaming lower bound and `κ = 0` upper bound in the two crossover clauses of Theorem 4(c), respectively;
- Temperature bounds (`hT_bounds`), nonlinear energy identity (`hEnergy_id`), conductive/radiative lower bounds (`hGcond_min`, `hErad_ge`), and normalized comparison sandwich in Theorem 5(a); integrated Eddington momentum/conduction balance (`hMomBal`) in Theorem 5(b); and the 4-term entropy balance (`hBalance`), logarithmic conduction bound (`hScond_ge`), and signs of the three integrated radiative totals in Theorem 5(c).

The full exact list of hypotheses for every compared declaration is given in [RegistryChallenge.lean](RegistryChallenge.lean), with module summaries in [WHAT_TO_READ.md](WHAT_TO_READ.md) and claim-by-claim notes in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to Verify

Install [elan](https://github.com/leanprover/elan) (Lean 4.37.1 is pinned in `lean-toolchain`), then from this `lean/` directory run:

```bash
bash scripts/check.sh
```

Expected final output:

```text
AUDIT PASS: 18 main theorems + 6 witnesses verified; zero custom axioms; zero sorrys.
...
Your solution is okay!
ALL CHECKS PASSED
```

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
