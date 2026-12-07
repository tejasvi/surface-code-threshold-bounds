# Certified lower bounds on the optimal-decoding threshold of the surface code: programs and Lean proofs

This repository holds the software of the paper "Certified lower bounds on the optimal-decoding threshold of the
surface code" by Tejasvi S. Tomar: the three Lean 4 developments that prove the theorems of its Section 2, the registered
programs of its certificates, and the records used to check them (directory `records/`), without the sample data. The
paper and the data are in the external records cited in the paper's "Code and data" section.

Theorem 2.5 rests on three conditions, (V6), (Hcov) and (Bin), and holds with confidence 1 - 10^-9. So, under these conditions and with this confidence, the optimal threshold of the planar code under independent bit flips is at least 0.105.

| path | content |
|---|---|
| `lean/lean_ml/` | Lean proofs of Theorem 2.5 and of the bound at p = 0.104 (library QECML) |
| `lean/lean_d1/` | Lean proofs of Theorem 2.6 (library QECD1) |
| `lean/lean_counting/` | Lean proofs of Theorems 2.1 to 2.4 (libraries QEC and QECCountComp) |
| `lean/*.SHA256SUMS` | the SHA-256 of every file of each Lean tree; the paper gives the SHA-256 of these three files |
| `lean/*_axioms.txt` | the axioms on which each main theorem depends, as printed by Lean |
| `programs/code_c105/`, `programs/code_c104/` | the registered programs of the certificates at p = 0.105 and p = 0.104, as in the data record |
| `programs/counting/`, `programs/measurement_errors/` | the programs of the counting certificates and of the certificate under measurement errors, as published in the data record |
| `records/` | the registration documents and registrations of the two certificates, the member lists of their archives, the outputs of their analyses, the replay summaries and the redaction tables |
| `tools/` | the registered kit of the run at p = 0.105, with its analysis and replay programs |

Each Lean tree has a README with build instructions. All three use Lean 4.35.0-rc3, pinned by `lean-toolchain` and
`lake-manifest.json`. In `lean_ml/` and in `lean_d1/`, `bash scripts/build.sh` builds the library and prints the axioms
of the main theorems. In `lean_counting/`, the modules of the general argument build in a few minutes; the data and
kernel check modules of the large certificates are regenerated from the certificate files in the data record, as
`lean_counting/README.md` explains.

To check a Lean tree against its checksum list:

    cd lean/lean_ml
    sha256sum -c ../lean_ml.SHA256SUMS

The registered analyses read the sample data, which are in the data record; the data record's README gives the commands.

`CITATION.cff` gives the paper's citation. The Lean sources and the programs are licensed under the Apache License 2.0
(`LICENSE-APACHE-2.0.txt`), and the records under the Creative Commons Attribution 4.0 International license
(`LICENSE-CC-BY-4.0.txt`). Copyright 2026 Tejasvi S. Tomar.

The file `lean/lean_counting/QEC/KChecks/T8K/tree.json` (108 MB) is stored with Git LFS; install Git LFS before
cloning, or download the Lean archive from the Lean record cited in the paper.
