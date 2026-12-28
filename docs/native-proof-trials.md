# Native proof and search trials

Read the problem's literature and statement prescreen before starting a proof run.

| Trial | Result | Interpretation |
| --- | --- | --- |
| English lemma search, frozen 30 questions | 6/30 top-eight hits; earlier searches scored 5/30 and 8/30 | Below the required 21/30. No tuning or repeat. |
| Twenty existing theorems | 12/20 first attempts; 20/20 after eight authorized startup replacements | Both kernels accepted every counted proof. Independent mathematical reading found no forwarding alias. |
| Checked-lemma reuse | Both arms passed both kernels; 53.19 s without the helper and 53.65 s with it | The second arm copied and used the checked helper. One pair establishes functional reuse, not a speed or proof-rate benefit. |
| Model-written C++ search | Independent finite checker accepted the witness; associative and wrong-size controls were rejected | The agent wrote, compiled and ran its own search in 33.78 s. The first launch failed before a model turn and remains recorded. |
| Literature and statement prescreen | 10/10 known solutions identified, 2/2 broken statements flagged, 0/8 intact targets marked doubtful for wording | All three frozen thresholds passed; the earlier program scored 6/10, 2/2 and 4/8. Scoring matched cited identifiers, not the cited proofs. |

The theorem comparison used 300 seconds per attempt with a native agent and
search tools. The earlier 5/20 baseline used 45 seconds without model calls.
These conditions do not isolate the effect of search. Existing library lemmas
were allowed; the results assert neither novelty nor rediscovery from first
principles. In particular, one accepted proof reduces the target to a stronger
additive factorization identity.

Direct LeanExplore access did not implement a filter excluding names absent
from the pinned Mathlib before they reached the prompt. Three distinct absent
names occurred among the frozen search responses. Final proof checking remains
independent of search output.

An independent reviewer checked all twenty accepted proof bodies and all
twenty-eight retained attempt records. Export hashes and dependency-check
results were retained, while raw dependency exports are regenerated on demand
through offline verification.

The completed-trial archive has SHA-256
`6e34e721b11b2b30c0a2e1e9e603263d968d01920967971ad48db80fbe16197b`. Detailed
generated results and raw trial snapshots are kept outside Git.

The prescreen ran with a 600-second total limit per target. Ten targets had
separate blind-translation and research sessions; ten had research sessions
only. Total target wall time was 2,246.68 seconds. All thirty prescreen
sessions exited successfully without retries.
