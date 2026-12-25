# The end-to-end proof

The starting point for review is [SpherePacking51.lean](SpherePacking51.lean). The final statements use the following definitions.

| Theorem in `SpherePacking51` | What it establishes |
| --- | --- |
| `upper` | A strict rational bound for `SpherePackingConstant 51`, the supremum |
| `arbitrary` | For any set of centers and any positive real radius, assuming only pairwise separation, the limsup of the fraction covered by closed balls satisfies the strict bound |
| `comparison` | Both open intervals for the percentage decreases |
| `saved` | The strict absolute gap to the recentered objective, and the ordering of the previous objectives |

The bound is uniform. Merely proving a strict inequality for each packing separately would not by itself give the strict inequality for the supremum. The proof of `upper` first bounds the supremum by a common objective and places that objective strictly below the rational endpoint.

## Build

Use Python 3.11 or newer, Git, and the [Lean 4.37.0 toolchain](lean-toolchain) including Lake. Run the following commands **in this directory**. The first run may download dependencies and the mathlib cache. Keep [lake-manifest.json](lake-manifest.json) in place.

```sh
python -B -S build.py --cache
```

The [build driver](build.py) checks the pinned Git revisions and the tracked dependency files, scans 141 local Lean sources, compiles in dependency order, runs `lake --no-cache build`, and checks the four `#print axioms` results. These name only `propext`, `Classical.choice` and `Quot.sound`. Arithmetic witnesses use kernel reduction. There is no new axiom, admitted lemma or external solver hypothesis in the four statements.

- With dependencies already available, omit `--cache`. For lower peak memory, add `--width 1`. Large integer reductions take time even on a fast machine.
- Use `python -B -S build.py --list` to inspect the build order without compiling. `--start N` resumes at a zero-based source index. Lake still checks dependencies and the final target. Full reproduction starts at zero.
- The final target also builds directly with `lake --no-cache build` after dependency setup. The driver limits the size of each invocation and checks the final output.
- New logs go to `run-logs/`. The repository's [evidence](../evidence/README.md) is never used as a proof input.

## Export and replay

After the build, these commands produce a fresh NDJSON export and check it three ways. They use programs from the pinned Lean distribution. Make sure its `bin` directory is on `PATH`. In a POSIX shell, `export PATH="$(lean --print-prefix)/bin:$PATH"` does this for that shell.

```sh
python -B -S export.py run-logs/proof.ndjson
python -B -S recheck.py run-logs/proof.ndjson main --threads 1
python -B -S recheck.py run-logs/proof.ndjson ron --threads 3
python -B -S recheck.py run-logs/proof.ndjson nanoda --threads 2
```

The exporter refuses to overwrite an existing file. Pass `--inspect` to audit an existing one, or use a fresh filename. Allow roughly half a gigabyte for the export in addition to the build and dependencies. For an explicit comparison with the distributed run, append `--sha256 DIGEST` to each replay command using the digest in [export.log](../evidence/export.log). The exact serialization can depend on the toolchain and environment. A differing digest calls for inspecting the local export and replaying it.

[export.py](export.py) specifies 17 roots. It checks the declaration names and axiom list in the stream. Its coverage test tracks 758 entries across the named groups, including all 324 pieces and 323 joins. This is an audit of coverage. [recheck.py](recheck.py) invokes the actual checkers, records executable and proof hashes, checks return statuses and compares the proof digest again after replay. The three modes above run Lean's `leanchecker --from-export`, `con-ron --verified`, and `nanoda_bin` with unlisted axioms rejected. Other optional modes in the driver are outside the reported validation.

## Source guide

- [Basic definitions](CohnElkies/SpherePacking/Basic.lean), [periodic approximation](CohnElkies/SpherePacking/PeriodicApproximation.lean) and [closed balls](PackingM/Closed.lean) connect the formal packing constant to the expanded statement. These include the treatment of boundaries and the absence of a density-limit assumption.
- [Periodic energy](PackingM/PeriodicEnergy.lean) and [unrestricted bound](PackingM/Unrestricted.lean) use Poisson summation, a Gram inequality and orbit counting. The [paper](../paper/sphere-packing-51d.pdf) gives a second analytic argument by finite windows.
- [Matrix data](PackingM/Matrix51.lean), [radial data](PackingM/Radial51.lean), [exterior](PackingM/Outer51.lean) and [interior cover](PackingM/FullCube51.lean) establish the finite base certificate. [Shrink](MPlus/Shrink.lean) and [D51](MPlus/D51.lean) adjust the origin feature, check the new contact condition and give the final endpoint.
- [Budget](PackingStudy/Budget.lean), [shell allowance](PackingStudy/Allowance51.lean), [Fourier data](PackingStudy/Fourier51.lean) and [earlier objectives](PackingStudy/Earlier51.lean) establish the comparisons. The [minimum cost](SpherePacking51/Minimum.lean) and [comparison](SpherePacking51/Comparison.lean) modules specialize the auxiliary theorems.
- The JSON files are not read by Lean. [audit/link.py](../audit/link.py) compares the two representations. Linking the earlier inputs to a dated public source and investigating priority are separate, non-formal checks.

For third-party sources, see [provenance](../PROVENANCE.md), [notice](NOTICE-CohnElkies) and [license](LICENSE-CohnElkies).
