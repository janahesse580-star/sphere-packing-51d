# Reproducing the bound

Start in the repository root. Python 3.11 or later suffices for the arithmetic, diagnostics and source comparisons. No step uses an optimization package. Use the standard interpreter with assertions enabled. The programs refuse `-O`.

## Choose a check

| Goal | Command | Additional inputs |
| --- | --- | --- |
| New bound, all finite conditions | `python -B -S verify.py --bound-only` | [angular.json](../data/angular.json), [radial.json](../data/radial.json), [cube.py](../cube.py) |
| Add the earlier and recentered objectives | `python -B -S verify.py` | [comparison.json](../data/comparison.json) |
| Run all offline checks below | `python -B -S audit/check.py` | The complete checkout |
| Prove the unrestricted bound in Lean | See the [formal build guide](../formal/README.md) | Lean, Git, Lake and the pinned dependencies |
| Reconstruct the public source data | `python -B -S audit/bind.py --fetch` | 16 HTTPS reads |
| Check the restriction comparison | `python -B -S audit/restrictions.py --fetch` | 45 HTTPS reads |

`--skip-cube` intentionally skips the interior cyclic sign. It is a diagnostic option and cannot certify the bound. Python’s offline arithmetic proves the finite inequalities used in the [paper](../paper/sphere-packing-51d.pdf). The Lean route includes the analytic reduction to arbitrary packings.

## Audit the arithmetic

The field names below refer to the JSON files. A packed vector `[d,a0,...,am]` represents $a_i/d$ with $d>0$. Polynomial coefficients appear in increasing powers. The strings used for fractions have exact rational values.

1. In [verify.py](../verify.py), `fourier` expands the normalized Laguerre series in `delta`. Alternating its signs gives the frequency polynomial. The contact point in the variable $X=\pi\|x\|^2$ is 22.
2. Each packed `blocks` row gives the upper triangle of a symmetric matrix in the order 11, 12, 13, 22, 23, 33. The normalization by $q^2$ has already been made. `matrices` checks all principal minors. `schur` computes the minimal constant-block charge by a determinant ratio and checks the resulting singular extension. The origin cross vector for the new bound is `shrink` times `seed` divided by `q`. The parameter `gain` multiplies the entire kernel.
3. `angular` checks the six tensor Bernstein controls needed when a side reaches the cutoff. [cube.py](../cube.py) independently builds a binary partition for the interior case. Each leaf has a strict sign certificate from degree-two Taylor enclosures, integer outward rounding and a vertex maximum. The default run has 9,715 nodes, 4,858 leaves and maximum depth 29. The upper numerator for the unscaled cyclic expression is $-5591536013111926018784338161$ with denominator $2^{168}$.
4. `unit` uses partial sums and exact dyadic subdivision. `ray` checks a finite segment and every coefficient after translation to its right endpoint. `contact` compares with a lower Taylor polynomial for the exponential only after `correction` checks the sign of its full multiplier. The new frequency, spatial tail and contact checks use 286, 246 and 36 finite leaves, respectively.
5. `prior_pair` reconstructs the previous degree-71 pair from its factored frequency polynomial. Each factor vector lists the nonconstant coefficients. Its constant term is one. `prior_vector` already includes the division by $q$. `paid` gives the two endpoints, height, count, parity and integer polynomial for each charged shell. `cap` recomputes the zonal expansion and count. Gaps and the last ray are checked afresh.
6. `enclose` uses alternating rational series for the two arctangents in Machin's identity. `prices` cancels the common volume factor before comparing percentages. Each row below satisfies $k < 10^{45} U < k+1$ for its **certificate objective** $U$.

| Objective | $k$ |
| --- | --- |
| Published inputs | `137012081541418262802154527560750285407` |
| Earlier certificate with the tighter origin cost | `137012081445211842635690846711805600276` |
| New | `137005915158352377127049796865432314638` |

The strict upper endpoint for the density is the last integer **plus one**, divided by $10^{45}$. The lower endpoints apply only to the costs of these certificates.

## Independent checks and their scope

[audit/check.py](../audit/check.py) verifies [SHA256SUMS](../SHA256SUMS), runs the full arithmetic, invokes the three checks below and lists the local Lean dependencies. It neither builds Lean nor contacts the network. Extra files such as downloaded dependencies are ignored by the manifest. A hash manifest detects changes relative to the copy supplied. Record the repository commit separately if provenance matters.

- [audit/link.py](../audit/link.py) compares both sets of radial coefficients, the matrix decompositions and six angular polynomials per kernel, the origin costs, the 11 charged shells and the code data against the Lean sources. It checks upstream file hashes. Its text extraction is a consistency check, separate from Lean elaboration.
- [audit/tests.py](../audit/tests.py) exercises 12 intentionally invalid cases. They include a missing origin vector, an indefinite block, a wrong code bound and a positive cyclic form. It also tests 3,040 fixed-point products and 76 inverse roots against rational inequalities. These samples diagnose implementation errors. The full sign proof uses enclosures on entire boxes.
- [audit/closed_form.py](../audit/closed_form.py) checks a [continuous family of comparator values](closed-form.md) on six radius intervals. This is a priority check, separate from the proof of the new bound.

The two optional network scripts check byte counts and SHA-256 digests before processing public data. No program from a comparison repository is run. To use saved files, replace `--fetch` with `--local PATH`. For [bind.py](../audit/bind.py), supply the directory containing `geometry/` and `scalar/` from the [historical certificate](https://github.com/alexlegeartis/SpherePackings/tree/1b95e843f074417369fe054a00c3a4dc007db098/verifications/general51_jointp6_20261117). For [restrictions.py](../audit/restrictions.py), supply the [directory containing the individual JSON certificates](https://github.com/alexlegeartis/SpherePackings/tree/98b7a811b7d90c672592afa1bf0e49ee647305c8/research/two_shells_20261225/certificates). The [search notes](priority.md) explain this additional comparison.

## Typesetting

The English [source](../paper/sphere-packing-51d.tex) and Chinese [source](../paper/review-zh.tex) are self-contained LaTeX documents. With Tectonic and its TeX resources installed, use a separate working copy for typesetting.

```sh
cd paper
tectonic sphere-packing-51d.tex
tectonic review-zh.tex
```

The Chinese text uses xeCJK and Fandol fonts. PDF bytes can change with the TeX environment, fonts and build metadata. The supplied hashes apply to the distributed files.
