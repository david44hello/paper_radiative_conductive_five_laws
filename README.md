# Near Equilibrium, Conduction and Radiation Together Carry at Least Their Sum and at Most Rosseland's Limit, in 3D at Every Optical Depth

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/VLDHJ.MZNNM  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25765025  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25765024

## Abstract

In foams, aerogels, ceramic tiles and multilayer insulation, heat travels by conduction and by thermal radiation at the same time, and the two exchange energy at every interior point. How much heat flows when both act together? We prove five laws for steady heat flow between a hot and a cold wall, mainly in three dimensions. For continuous media we assume a weak solution with finite dissipation and natural integrability and comparison bounds. (1) For small temperature differences the coupled conductance is at least the sum of the conductances of conduction alone and of radiation alone, and at most that of Rosseland's diffusion model. This holds at every optical depth, for media that vary in space and with frequency, and for diffuse walls of any emissivity. (2) In the same regime, enclosed transparent voids, where Rosseland's conductivity is infinite, raise the conductance only up to a finite ceiling. In an opaque solid this ceiling does not depend on the temperature. (3) Again for small differences, at fixed extinction and with isotropic or Rayleigh scattering, a medium that only scatters has the smallest conductance in every geometry. In the diffusion model of a gray slab with constant conductivity, extinction proportional to $T^{3/2}$ is the best use of a given optical depth, and it lowers the heat flow by up to $10\%$. (4) In multilayer insulation, modeled as a network of shields and spacers, the excess over the sum is given by the parallel sum of two matrices for small differences. In chains of layers with proportional conductances there is no excess, also with the full $T^4$ law. (5) At any temperature difference, a gray medium whose conductivity and optical coefficients do not depend on the temperature carries at least $16/25$ of the heat flow of conduction alone plus all of the heat flow of radiation alone. If instead the conductivity grows like $T^3$, the bounds of the first law hold without change. The proofs rest on a minimum principle and a matching maximum principle for the coupled linearized equations. Numerical solutions in one and three dimensions agree with the bounds for gray media.

## Contents

- `paper/radiative_conductive_five_laws_v1.pdf`: the paper (v1, 36 pages).
- `paper/radiative_conductive_five_laws_v1.tex`: its LaTeX source.
- `paper/fig1_all_regime_bridge_and_nonlinear.pdf, paper/fig2_3d_gpu_benchmarks.pdf, paper/fig3_nasa_experimental_validation.pdf`: the figures.
- `lean/`: Lean 4 (`v4.37.1`) formalization (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`).
- `LICENSE`: copyright and licensing terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_radiative_conductive_five_laws/tree/main/lean

The `lean/` folder contains a Lean 4 (`v4.37.1`) formalization of 18 compared statements (`5` unconditional and `13` conditional, no custom axioms) covering Master Lemma 0 and Theorems 1–5 of version 1 of the paper, checked with Lean 4, `nanoda`, and `lake comparator` (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, and `scripts/check.sh`). This is a partial formalization: cited analytical PDE/variational results and specific intermediate steps of this paper's own proof are supplied as explicit typed hypotheses rather than proved in this repository, and the Section 8 numerical benchmarks and 328 NASA measurements are outside Lean scope (summarized in [`lean/README.md`](https://github.com/david44hello/paper_radiative_conductive_five_laws/blob/main/lean/README.md) and [`lean/WHAT_TO_READ.md`](https://github.com/david44hello/paper_radiative_conductive_five_laws/blob/main/lean/WHAT_TO_READ.md); read each Lean declaration and its referenced definitions for every hypothesis).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](https://github.com/david44hello/paper_radiative_conductive_five_laws/blob/main/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_radiative_conductive_five_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_radiative_conductive_five_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 18:41:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982205** (`2026-12-29 19:19:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_radiative_conductive_five_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_radiative_conductive_five_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (26 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-29 23:27:17 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 23:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
