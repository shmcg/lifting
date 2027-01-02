# Analytic recovery in Lean

This extension builds on the [Recovery package at e40b731](https://github.com/shmcg/lifting/tree/e40b731fea445dcca2f35e530d10eda12b42c12d/Recovery). The theorem numbers refer to the edited manuscript.

```lean
import Lifting.Analytic

#check BaseLimit.sharp_exponent
#check BaseLimit.selector_threshold
#check MaskedIP.obstruction
#check Pointwise.pointwise_information
#check Pointwise.joint_transcript
#check CliquePSD.slack_separation
```

**Theorem 5.7.** For a gadget with connected biregular color graphs, [the sharp exponent theorem](Lifting/Analytic/HCThreshold.lean) equates three conditions for $1\le p\le 2$. The exponent lies strictly above the common diagonal hypercontractivity threshold, indicators admit the bound with prefactor one, and nonnegative factors admit a uniform finite prefactor. The base can vary between the statements. [The definitions](Lifting/Analytic/HCDefs.lean) quantify over all lengths and use exact weighted subcube expansions.

The single-coordinate inequality holds at the threshold. Positive recovery fails there even for indicators with a finite prefactor. [The selector](Lifting/Analytic/Selector.lean) has threshold $1+1/\sqrt{2}$. For [masked inner product](Lifting/Analytic/MaskedExample.lean) on six address bits, Lean proves the sharp norm $1/8$ and the necessary condition $p>8/7$ for recovery. This example separates the spectral bound from the exponent criterion.

**Theorem 7.8.** [Pointwise information lifting](Lifting/Analytic/Information.lean) supplies one base $\gamma>1$ for all lengths, finite answer types, promised search problems, nonnegative errors and reference words. For any valid deterministic bit budget $b_g$ for the gadget, the comparison in bits is

$$
2\log_2(\gamma) Q_\epsilon(z)\le I_\epsilon(z)\le b_g Q_\epsilon(z).
$$

The [costs](Lifting/Analytic/Pointwise.lean) are infima over finite randomized decision trees and finite protocols. Correctness is required on the entire promise. Expected cost is charged at $z$. The declaration `information_of_recovery` keeps the base from a given positive recovery bound, and `finite_budget` constructs a deterministic protocol for every finite gadget.

[Joint transcript sampling](Lifting/Analytic/Transcript.lean) uses a finite public seed and local randomized binary messages. It retains the seed and the path, including paths with zero mass at the reference word. The same decision tree realizes their conditional law on **every** fiber. The expected number of queries at $z$ is at most $\operatorname{IC}_z/(2\log_2\gamma)$. The proof derives [the mean-width estimate](Lifting/Analytic/InfoMean.lean) from recovery and constructs [the sampler](Lifting/Analytic/ExactSampler.lean) with an exact residual distribution. The lemma `logInfo_eq` identifies the log-likelihood expression with the entropy calculation before conversion from nats to bits.

**Corollary 8.7.** The [matrix model](Lifting/Analytic/SlackModel.lean) includes every choice of the clique vertices and every cut. For odd $n$ the common allowance is $a_n=(1-n^{-2})/4$. The [separation](Lifting/Analytic/SlackSeparation.lean) proves that the entrywise minimum is attained. It lies between $n/2$ and $3n+1$ for every odd $n\ge 3$. The uniform shift has PSD rank between $\exp(cn)$ and $4^n$ for some $c>0$ and all sufficiently large odd $n$.

The [linear lower bound](Lifting/Analytic/SlackLinear.lean) uses an XOR restriction and independence of degree-two Fourier coefficients. This proves the stated asymptotics with $n/2$ in place of the manuscript proof's auxiliary $2n-1$. The [uniform-shift proof](Lifting/Analytic/SlackShift.lean) combines the existing SOS recovery theorem with a [middle-layer Gram construction](Lifting/Analytic/SlackExtend.lean) proved in Lean.

## Verification

From the Recovery directory, run

```sh
lake exe cache get
./verify.sh
```

The script builds the six library roots, compares each audit with its recorded output and [replays](Replay.lean) the project in Lean's kernel. [CheckAnalytic.lean](CheckAnalytic.lean) checks every declaration in the new modules, including auxiliary lemmas, against the allowlist `propext`, `Classical.choice`, `Quot.sound`. See the [audit](analytic-audit.txt) and [kernel record](kernel-replay.txt).

The verification run used local caches of the pinned packages with a temporary path manifest. The distributed project retains the original Git manifest and Lean 4.37.0-rc2 toolchain.
