# Zhang’s deletion question has an affirmative answer

For every integer $n\ge5$ and every positive $r\le n-2$, deleting
speed $r$ from $[n-1]$ leaves a set of speeds with loneliness strictly
greater than $1/(n-1)$. The same conclusion holds for $n=4$. At $n=3$,
the sole admissible deletion leaves speed 2, with maximum distance $1/2$.

## Source and scope

Yuhan Zhang asks this exact question in Question 8.4, section 8, page 18
of *Tight instances of the Lonely Runner Conjecture: one-entry modifications
and the growth of speeds*. Section 2.3 credits Liu’s Theorem 18 with the
exact value for deletions in the lower half. Zhang’s Theorem 2.9
supplies a modular-inverse witness whenever the denominator lies in the
indicated interval. The upper-half construction below supplies
the remaining range. The fixed v3 PDF and the unversioned PDF are
byte-identical. The arXiv submission history confirms that v3 is latest.
The publisher endpoint for Liu’s article returned a verification page.
Its exact lower-half formula is attributed through Zhang’s citation.

[Zhang, fixed v3](https://arxiv.org/pdf/2608.13599v3#page=18)
· [Zhang, Theorem 2.9](https://arxiv.org/pdf/2608.13599v3#page=7)
· [Liu, 2008](https://doi.org/10.11650/twjm/1500404981)

The targeted arXiv deletion search returned Zhang’s paper. The broader
search found *Reflections and lonely runners* by Fei Peng, another paper
on bounded speeds, and Jose Capco’s denominator questions. Their
inspected claims have different quantifiers or conclusions.
The Lean4Human problem catalogue queries “lonely” and “deletion”
reached their end markers. The related general Lonely Runner Conjecture
topic had one admission PR in its combined index and no further issue
or PR. A prior local audit of Peng concerns his Conjecture 6.1 on finite
sets of holes, a different statement. The papers index was sampled on
its first page. OpenAlex and Semantic Scholar citation lookups returned
HTTP 429. No complete answer to this exact question was located within
the checked scope.

[Peng](https://arxiv.org/pdf/2612.20846v2)
· [Capco](https://arxiv.org/pdf/2612.37624v1)
· [General Lean4Human topic](https://lean4human.org/problems/L4H-20261212-193928-F05A-LonelyRunnerConjecture)

## Proof

Write $m=n-1$ and suppose $1\le r<m$. The retained speeds are the
integers $i$ with $1\le i\le m$ and $i\ne r$. Write
$\|x\|=\min_{z\in\mathbb Z}|x-z|$.

If $r>m/2$, take $t=1/r$. The only positive multiple of $r$ among
the original speeds is $r$ itself. Therefore $i\bmod r$ lies in
$[1,r-1]$ for every retained speed, so $\|it\|\ge1/r>1/m$.

The lower half also has a short rational-witness proof. Suppose
$2r\le m$. Find an integer $D$ with

    m+r+1 ≤ D ≤ 2m−1,   gcd(D,r)=1.

When $m=2r$, take $D=3r+1$. Since $m\ge3$, this case has $r\ge2$,
and $3r+1\le4r-1$. When $m\ge2r+1$, take
$D=r\lfloor(2m-2)/r\rfloor+1$. Put $b=(2m-2)\bmod r$.
Then $0\le b\le r-1$, $D=2m-1-b$, and
$D\ge2m-r\ge m+r+1$. Both choices have $D\equiv1\pmod r$,
so both are coprime to $r$. This includes $r=1$, when $D=2m-1$.

Choose the inverse $a$ of $r$ modulo $D$, with $1\le a<D$,
and take $t=a/D$. For a retained speed $i$, the residue $x=ai\bmod D$
is neither 0, 1, nor $D-1$. Indeed $rx\equiv i\pmod D$. At $x=0$
this contradicts $1\le i<D$. At $x=1$ it would force $i=r$.
At $x=D-1$ it would force $i+r\equiv0\pmod D$, contradicting
$0<i+r<D$. Thus $\|it\|=\min(x,D-x)/D\ge2/D>1/m$.

In both cases the witness is rational, lies in $0<t<1$, and gives
one common lower bound strictly greater than $1/m$ for every retained
speed. This proves the strict inequality for the maximum over time.

## Verification

`LonelyRunnerDeletion.deletion_strict_loneliness` formalizes the
entire witness argument in Lean using the distance to `round x`.
Mathlib’s `round_le` identifies this with distance to the nearest
integer. `three_boundary` verifies the obstruction at $n=3$.
The Lean toolchain is 4.35.0 and the Mathlib commit is
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

The independent script `sh lonely-deletion-witnesses.sh` checked
every parameter pair with $3\le m\le300$ and $1\le r<m$. It verified
44,849 parameter pairs and 8,955,049 retained-speed residues. At $n=4$
it reports $t=1/5$ for $r=1$ and $t=1/2$ for $r=2$.
At $n=5$ it checks the half-boundary $r=2$, using $t=4/7$,
and the upper-half case $r=3$, using $t=1/3$.

From the pinned environment, compile and replay using the absolute
directory of this note as `proof_dir`.

```sh
LEAN_PATH="$proof_dir" lake env lean --root="$proof_dir" --trust=0 -j1 \
  -DwarningAsError=true -o "$proof_dir/LonelyRunnerDeletion.olean" \
  "$proof_dir/LonelyRunnerDeletion.lean"
LEAN_PATH="$proof_dir" lake env leanchecker -v LonelyRunnerDeletion
```


## Relation to the Lean4Human target

DeletionF05A.lean imports the frozen Target.lean and proves its distance conclusion with a strict inequality for a runner whose signed relative speed magnitudes belong to the retained integer set. This specialization uses exactly the UnitAddCircle distance and the runner count in the frozen proposition. Arbitrary real speed families remain open. Compile the frozen Target.lean first, then LonelyRunnerDeletion.lean and DeletionF05A.lean in the same pinned environment. The latter two modules passed kernel replay.

The Codex literature agent (GPT-6) developed the rational witnesses and formalized the main theorem. The coordinating Codex agent (GPT-6) verified the source and formalized the specialization. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
