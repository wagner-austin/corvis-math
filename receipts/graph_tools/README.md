# Historical graph tool runs

These paired receipts record experiments on two execution environments.
They give the upstream revision, image digest, measured resources, checks
and rejected mutations for each run. The labels describe the checks run
then. The [current workflow](../../.github/workflows/proofs.yml) replays the
[standalone projects](../../problems/) and the [two-triangle certificates](../path_decomp_e5/).

| Experiment | What the receipt establishes |
| --- | --- |
| Flag algebras | HiGHS proposed a certificate for Mantel’s bound. The Lean checker accepted it with the standard axioms and refused a damaged matrix. |
| LeanSMS | The five-vertex Murty–Simon example used compiler axioms. Its graph claim remains a search result. |
| LRAT | Lean checked SAT refutations for the five-vertex Murty–Simon and seven-vertex Turán examples. The additional LeanSMS run checked only the generated SAT instance. Damaged certificates failed. |

The original inputs and tool integrations for these experiments are available
in the [historical tree](https://github.com/wagner-austin/corvis-math/tree/2d58a4bf69943cab72bd942d92087aed20fd6ac2).
