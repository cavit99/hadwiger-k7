# Every graph with no K₇ minor is seven-colourable

**Cavit Erginsoy · Verification materials · Version 1 · 12 December 2026**

Theorem 1.1 states that every finite simple graph excluding K₇ as a minor admits a proper colouring with at most seven colours. The paper uses cited results from the literature. The Lean proof establishes the deduction from seven explicit hypotheses. The seven upstream proofs remain external. The Python check separately reproduces the finite enumeration in Proposition 5.3.

## Quick start

[Read the paper](main.pdf) · [Zenodo DOI: 10.5281/zenodo.25137601](https://doi.org/10.5281/zenodo.25137601) · [LaTeX source](main.tex) · [Main theorem](lean/SevenColour.lean) · [Lean output](logs/lean.txt)

From the repository root, run `cd paper/k7-seven-colour`. Run the following commands from this directory in a macOS or Linux shell. The [verification ZIP on Zenodo](https://zenodo.org/records/25137601/files/seven-colour-verification.zip) provides the same proof files, certificate and checks. In this checkout the manuscript files sit beside this README.

### 1. Check the 44 cases

Use Python 3.10 or later with assertions enabled. No packages, Lean installation or network connection are needed for this check.

```sh
python3 finite/replay_links.py
```

Expected output, also in [logs/finite.txt](logs/finite.txt)

```text
Representatives [1, 1, 2, 4, 9, 24, 75, 122, 109, 44]
Verified extensions [1, 2, 5, 14, 49, 191, 439, 406, 133]
Final certificates {'direct': 21, 'one-label': 23}
```

The script reads [links44.json](finite/links44.json) next to it. It enumerates admissible maximum-degree extensions at each order, checks their explicit relabellings and verifies a witness for every final representative. Of 44 representatives, 21 supply eligible neighbours directly and 23 have a Kempe-chain exclusion certificate. The Lean coverage and terminal proofs are checked independently of the Python script.

To regenerate the certificate and compare all ten generated Lean sources byte for byte, run `python3 -B finite/check_sources.py`. This optional check writes no source files. The generator and the Lean source renderers are outside the proof. The two verification procedures use the committed inputs directly.

### 2. Check the theorem in Lean

Install [Elan, the Lean toolchain manager](https://lean-lang.org/install/), Git, curl, Python 3.10+ and the usual C build tools for your system. On macOS the Xcode command line tools suffice. Make sure `lean` and `lake` are on your PATH. Allow network access for the first setup, several GB of disk space and several minutes for compilation. No separate copy of the author's repositories is required.

Start in the same folder as this README. Run each line in order. Stop if a command fails.

```sh
cd lean
lean --version
python3 prepare.py
python3 verify.py
```

* The first command puts you next to [lean-toolchain](lean/lean-toolchain). Elan selects **Lean 4.19.0** there. If it does not install the toolchain automatically, run `elan toolchain install leanprover/lean4:v4.19.0` and retry.
* [prepare.py](lean/prepare.py) fetches shallow Git checkouts of the nine revisions in [lake-manifest.json](lean/lake-manifest.json) and runs Lake's targeted Mathlib cache download. Mathlib is pinned to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Run this step once per fresh extraction. Keep the manifest unchanged.
* [verify.py](lean/verify.py) compiles the project serially into a new temporary directory on each invocation. It checks the locked revisions and prints the definitions, theorem types and axiom reports requested by [Audit.lean](lean/SevenColour/Audit.lean). The last two census modules may take longer than the others. Leave the process running until it exits. No precompiled project objects are included.
* If you already have a matching Lake packages directory with the required Mathlib objects, skip preparation and run `python3 verify.py --packages /absolute/path/to/.lake/packages` from the lean directory. An absolute path to a Lean 4.19.0 binary can be given via `--lean`.

Success means an exit code of zero and a final report containing both lines below. The [reference log](logs/lean.txt) includes the full statement and the seven hypotheses.

```text
'SevenColour.seven_colourable' depends on axioms: [propext, Classical.choice, Quot.sound]
Dependency closure: 114 modules
```

The final digest incorporates the compiler's version string, the Lake manifest and the imported project sources. It may vary by platform. The compiler checks proof terms. The digest only identifies inputs. To save your own log, run `python3 verify.py > ../my-lean-run.txt` from the lean directory and check its exit status.

If setup stops at a missing dependency, check network access to GitHub and Mathlib's cache. If the lock or a package revision differs, start from a fresh extraction. A partial log or an interrupted build does not establish success.

## How to read the result

[SevenColour.lean](lean/SevenColour.lean) proves `SevenColour.seven_colourable` for every finite vertex type. Its conclusion is `G.Colorable 7` under exclusion of the complete graph on seven vertices as a minor. Two type checks at the end of [Audit.lean](lean/SevenColour/Audit.lean) state the target directly, for arbitrary finite types and for numbered vertices.

The seven arguments below are propositions given to the theorem. They are distinct from Lean's foundational axioms printed by `#print axioms`.

| Argument | Input used | Definition |
|---|---|---|
| mc | Mader, connectivity of contraction-critical graphs | [MaderConnectivity](lean/SevenColour/SectionTwo.lean) |
| me | Mader, extremal edge bound for K₇ minors | [MaderEdgeBound](lean/SevenColour/SectionTwo.lean) |
| rst | Rolek, Song and Thomas, Theorem 1.2(i)–(ii) | [RSTDegrees](lean/SevenColour/SectionTwo.lean) |
| dv | Dvořák, five-rooted density theorem, Theorem 4 | [RootedTargets](lean/C21/RootedSeparation.lean) |
| kt | Kawarabayashi and Toft, three five-cliques | [ThreeCliques](lean/SevenColour/FiveCover.lean) |
| five | Kriesell and Mohr, Theorem 7 | [FiveTargets](lean/SevenColour/KempeTarget.lean) |
| leaf | Kriesell and Mohr, Lemma 1 | [AddLeaf](lean/SevenColour/KempeTarget.lean) |

### Proof map

Some source names follow the numbering before the introduction was added. This table uses the section numbers in the accompanying PDF.

| PDF | What to inspect |
|---|---|
| §§1–2 | [Minimal counterexample](lean/SevenColour/Bridge.lean), [initial counts](lean/SevenColour/InitialCount.lean), [clique cover](lean/SevenColour/FiveCover.lean) |
| §3 | [Seven-cuts and prescribed contacts](lean/SevenColour/SectionTwo.lean) |
| §4 | [Boundary completion](lean/SevenColour/TripleCompletion.lean), [current boundary edges](lean/SevenColour/TripleRoot.lean), [triple bound](lean/SevenColour/SectionThree.lean) |
| §5 | [Census induction](lean/SevenColour/CensusInduction.lean), [finite lemma](lean/SevenColour/FiniteLemma.lean), [counting](lean/SevenColour/SectionFour.lean) |
| §6 | [Four sign choices](lean/SevenColour/EightDensity.lean), [eight-cut exclusion](lean/SevenColour/SectionFive.lean) |
| §7 | [Disjoint opposing edges](lean/SevenColour/SectionSix.lean) |
| §8 | [Two stars](lean/SevenColour/Stars.lean), [Hall assignment](lean/SevenColour/Hall.lean), [cyclic averaging](lean/SevenColour/SectionEight.lean), [assembly](lean/SevenColour.lean) |

The 114 checked modules comprise 90 SevenColour modules, 23 C21 modules and a temporary copy of Mathlib's Hall module compiled as SevenColourHall. The verifier takes this last file from the pinned Mathlib tree and checks its SHA-256 before compiling it. Other dependencies use the matching Lake cache. One imported C21 file uses `native_decide` for the older eight-vertex result `C21.EightCases.transitionsValid`. The axiom report for the seven-colour theorem contains no `Lean.ofReduceBool` or `sorryAx`. No claim is made that every unrelated declaration in the imported libraries has the same dependencies.

## Manuscript and provenance

[main.tex](main.tex), [references.bib](references.bib) and [main.bbl](main.bbl) accompany the PDF. To rebuild the paper without changing the tracked PDF, run `tectonic main.tex --outdir "$(mktemp -d)"` from this directory. A TeX installation is unnecessary for either verification.

The C21 source files come from [the earlier minor library](https://github.com/cavit99/hadwiger-k7/tree/8452633fbac949cf56141a1b5b17b0a2897cdf5b/paper/k7minus-six-colour/lean/C21). These 23 modules are frozen here so the verification procedure works from a standalone copy even if the earlier library changes. The [original MIT notice](lean/LICENSE-C21) is included. Mathlib is an external dependency licensed under Apache 2.0.

The article, manuscript source, guide, logs and certificate are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean and Python software in this directory is released under the [MIT License](LICENSE-MIT.txt). The article's disclosure describes the use of AI in proof discovery, formalisation, literature review and writing.

The [checksum list](SHA256SUMS) covers the release files in this directory, including the PDF, source, guide, generators and logs. To check it from this folder, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.
