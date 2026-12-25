# Verification records

These records document checks made on 25 December 2026 (UTC), on x86-64 Windows with Python 3.12.16 and Lean 4.37.0. The [verification guide](../docs/verification.md) and [Lean build guide](../formal/README.md) give the commands. A fresh run does not read these results as proof inputs.

| File | Recorded check |
| --- | --- |
| [arithmetic.log](arithmetic.log) | Four-file isolated run, full rational check, agreement of Lean inputs, negative controls and the continuous comparison |
| [sources.log](sources.log) | Fresh reads of the 16 earlier source files and 45 comparison functions, with digest checks |
| [build.log](build.log) | Lean version and 71 build batches followed by the default Lake target |
| [lake.log](lake.log) | Final Lake transcript, the four theorem statements and their axiom reports |
| [export.log](export.log) | 17 named roots, 758 tracked entries including 324 pieces and 323 joins |
| [replay.log](replay.log) | Three checker runs on the same exported proof |

The local project started without its own build products. Dependency sources were taken from local Git checkouts at the revisions in [lake-manifest.json](../formal/lake-manifest.json), with the mathlib cache. The release contains the 141 project sources and no dependency cache. Lake job counts include dependencies.

The exported proof stream contained 61,830 declaration records and 470,387,210 bytes. Its SHA-256 was

```text
c3e1f087f0a260a16410356c0e808ac610ab6319e096918a22a254fb18bcd8d9
```

The export is generated on demand. The three checkers are Lean's own kernel in export mode, `con-ron` in verified mode and `nanoda_bin` with a three-axiom allowlist. Executable digests in the replay log describe the binaries used on this platform. Timings, parallel progress and executable hashes can differ elsewhere.

For readability, the records group runs by task, normalize line endings and use the basename of the proof file in place of the local path. The replay log includes the checkers' full output in place of the wrapper's short tail. The nanoda run emitted no text and returned status zero. Raw byte counts refer to the original streams before presentation edits. No compiler or checker is included in this repository.
