# Verification record

[check.txt](check.txt) was recorded on 12 December 2026 on Windows x86-64. The source inputs were copied to a separate directory with the locked dependencies and their compiled cache. The project itself had no compiled artifacts there. All 17 project modules were built from source. The SHA-256 list at the end binds the transcript to the exact Lean sources, checks, toolchain, dependency manifest, Lake configuration and recording script.

| Check | Recorded outcome |
|---|---|
| Lean | 4.19.0, commit `6caaee842e94` |
| Warnings treated as errors | Build succeeded |
| Public named theorems | 50 types and transitive axiom lists |
| Union of axioms across all project declarations | `propext`, `Classical.choice`, `Quot.sound` |
| Module entries | 219, including 12 repeated occurrences of generated equation lemmas |
| Distinct declarations replayed | 207, including 148 theorem declarations |
| Exit codes | All zero |

The count of 148 includes private lemmas and automatically generated theorems. Sibling modules can ask Lean to generate the same equation lemma. [Replay.lean](../Replay.lean) compares level parameters, type, proof expression and mutual declaration list before counting a repeated name once. Other duplicate declarations fail the check.

[Audit.lean](../Audit.lean) collects transitive axioms using the imported project environment. Replay then constructs a new environment from the external imports alone, checks that no project names are already present, replays the project declarations and checks their presence afterwards. Both procedures use the pinned Lean implementation.

Reproduce from the repository root with `python verify.py`. The optional `--record` flag replaces the local transcript on success. Build progress, platform text and ordering of messages can differ across machines.
