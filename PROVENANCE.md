# Attribution and source map

The paper, the new certificate and the accompanying verification work are presented under the name **janahesse580**. OpenAI Codex assisted substantially with literature search, derivations, certificate construction, programming, checking and writing. The different arithmetic and proof-checking routes are computational cross-checks. They do not imply independent human review or endorsement by the authors cited below.

## Mathematics and data

- [Henry Cohn and Noam Elkies](https://doi.org/10.4007/annals.2003.157.689) provide the Fourier-analytic framework. [Henry Cohn, David de Laat and Andrew Salmon](https://arxiv.org/abs/2206.15373), Section 2.2, equation (2.4), give the cyclic three-point condition.
- [Alexey Kravatskiy, SpherePackings](https://github.com/alexlegeartis/SpherePackings/tree/1b95e843f074417369fe054a00c3a4dc007db098/verifications/general51_jointp6_20261117) supplies the earlier 51-dimensional kernel and bound. The three profile powers 6, 10 and 14, the cutoff, and the normalized angular matrices in [angular.json](data/angular.json) come from that work. The shared angular data are essential to the new result.
- [radial.json](data/radial.json) contains the degree-115 coefficients, gain, origin seed and shrink factor used here. The new certificate proves the sign on the entire exterior ray without a positive shell allowance.
- [comparison.json](data/comparison.json) is a compact mathematical reconstruction of the earlier radial factors, origin data, charged shells and spherical-code polynomials. [sources.json](data/sources.json) pins the 16 public input files by URL, length and digest. [bind.py](audit/bind.py) converts those data independently. The comparator's programs are neither bundled nor executed.
- [restrictions.csv](data/restrictions.csv) contains our auxiliary computations in dimension 51 from explicitly identified [public functions](https://github.com/alexlegeartis/SpherePackings/tree/98b7a811b7d90c672592afa1bf0e49ee647305c8/research/two_shells_20261225/certificates). These comparisons are separate from the theorem.

## Lean dependencies

Eight files under [CohnElkies](formal/CohnElkies) and [CohnElkiesForMathlib](formal/CohnElkiesForMathlib) are unmodified from [Seewoo Lee's CohnElkies refactor](https://github.com/seewoo5/cohn-elkies-refactor/tree/faf12d21dd315d8998aec11601fe005bb6f0769c). The [upstream notice](formal/NOTICE-CohnElkies) credits OpenAI's `ten-proofs` and the Sphere-Packing-Lean project. The [Apache License 2.0](formal/LICENSE-CohnElkies) and the notice are retained. File digests are in [vendor.json](formal/vendor.json) and checked by [link.py](audit/link.py).

The [toolchain](formal/lean-toolchain) and [Lake manifest](formal/lake-manifest.json) identify Lean and the external packages, including [mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). No generated dependency cache or third-party binary is included. Third-party terms apply to the corresponding materials. This release makes no additional blanket license grant.

## Suggested citation

janahesse580. *A certified three-point upper bound for sphere packing in dimension 51*. Research preprint, 25 December 2026. [Repository](https://github.com/janahesse580-star/sphere-packing-51d). For reproducible numerical comparisons, record the commit used.
