# AGENTS.md

AI: written by the assistant on 2026-12-15, at the end of the first session of
the diacritical project (run from `learning/rocq/coinduction/diacritical-companions`).
It records what took reading and discussion to establish. Untracked on purpose.

Roger leads the project. The assistant works with him as a peer who knows
bisimulation, coinduction and Rocq well. When stuck, ask Roger for suggestions:
he knows what he wants and part of how to get there.

---

## 1. Handoff

If you are a new session picking this up:

1. Read this file completely. Then read the memory index, which a session in
   this directory loads automatically.
2. Regenerate the paper texts (section 3); read the Diacritical Companions
   paper and the LMCS 2019 paper in full before touching code.
3. Read `../companion-and-tower` branch `experiments/diacritical`'s `TODOS.md`
   (`git show experiments/diacritical:TODOS.md`) for the older bot-run results
   (section 7). Treat them as hints, not foundations.
4. Check section 9 for the open questions and Roger's answers so far, and
   section 10 for the next step. Confirm with Roger before starting it.
5. Follow Roger's global proof workflow in `~/.claude/CLAUDE.md`: `*_scratch.v`
   copies, rocq-mcp to build proofs, targeted `make` to confirm, never commit
   scratch files.

Rote repository work: no code comments, plain commit messages, no Claude
attribution. Research commits may carry a co-author line when Roger asks.

---

## 2. Where things are (decided 2026-12-15)

- **Home base:** this repo, branch `diacritical` (local, unpushed). It is
  Pous's library with Roger's changes to the theory (`mon X` with an explicit
  carrier, ∐/∏ notations, paco/gpaco rules derived from
  the companion in `companion.v`) and upstream's elpi tactic layer
  (`tactics.v`, `reification.v`, `coinduction.elpi`, `tests.v`). icauto and
  monauto were removed. It builds with `make` on Rocq 9.3 + rocq-elpi.
- **It is allowed to diverge** from `~/home/learning-sandbox/learning/rocq/coinduction/pous-coinduction`,
  which is the interface work headed for Damien's upstream (branch
  `monauto-icauto` and the `elpi-*` branches). Port to a branch of
  pous-coinduction eventually, not yet.
- `companions/`: Schäfer & Smolka's development (Coq 8.5 + ssreflect; `order/`
  partly ported to Rocq 9). Not wired into the build.
- Other branches here: `experiments/diacritical` (old bot-run experiments,
  tracks `origin/dev`), `new-rocq-coinduction` and `old-rocq-coinduction`
  (the CPP paper's library; each 1 commit ahead of its remote). `-pinned` next
  door is a detached checkout for the paper's measurements; leave it.
- This repo's mechanization of BLP 2019 (pure lattice theory, no examples):
  `~/home/learning-sandbox/learning/rocq/coinduction/diacritical-companions`
  (bitbucket pl-uwr/companion), files `Lattice.v` … `MakeUpToImproved.v`.
  The same theory was ported onto Pous's lattices on `experiments/diacritical`
  (`Progress.v`, `Evolution.v`, `diacritical_companion.v`, `higherorder.v`,
  `makeuptoimproved.v`).
- ITrees: `~/home/research/coinduction/itrees-all/InteractionTrees` (branch
  `post-bugfix`, rocq-coinduction port) and `itrees-all/itrees-old/InteractionTrees`
  (paco, `bd356ec`). `examples/Nimp.v` in both.
- CTrees: `~/home/research/coinduction/ctrees-all/`.
- coinduction-examples: `~/home/learning-sandbox/learning/rocq/coinduction/coinduction-examples`,
  branch `rab-sandbox` on Roger's fork; `make newc` builds against this repo.

---

## 3. Sources

PDFs are in Zotero. Regenerate text with `pdftotext -layout <pdf> <out>.txt`
into a scratch directory.

| paper | Zotero key under `~/Zotero/storage/` |
|---|---|
| Biernacki, Lenglet, Polesiuk. *Diacritical Companions*. MFPS 2019 | `GQCG5IU9` |
| BLP. *Proving Soundness of Extensional Normal-Form Bisimilarities*. MFPS 2017 / LMCS 15(1) 2019 | `5TIN5LVP` |
| Pous. *Coinduction All the Way Up*. LICS 2016 | `UHJ4WNGZ` |
| Hur, Neis, Dreyer, Vafeiadis. *The Power of Parameterization in Coinductive Proof*. POPL 2013 | `TCRNQC62` |
| Schäfer, Smolka. *Tower Induction and Up-to Techniques for CCS with Fixed Points*. RAMiCS 2017 | `HSGQIY3Y` |
| Parrow, Weber. *The Largest Respectful Function*. LMCS 2016 | `MXSLUZXE` |
| Pous. *Coinduction: Automata, Formal Proof, Companions*. 2019 | `FIHNW59Q` |
| Danielsson. *Up-to Techniques using Sized Types*. POPL 2018 | `YCTMDFSE` |
| Madiot, Pous, Sangiorgi. *Modular coinduction up-to…*. LMCS 2021 | `35BNTCZG` |

Not in Zotero (fetch when needed):

- Zakowski, He, Hur, Zdancewic. *An Equational Theory for Weak Bisimulation via
  Generalized Parameterized Coinduction*. CPP 2020. https://arxiv.org/abs/2001.02659
- BLP. *A Complete Normal-Form Bisimilarity for Algebraic Effects and Handlers*.
  FSCD 2020. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2020.7
- Aristizábal, Biernacki, Lenglet, Polesiuk. *Environmental Bisimulations for
  Delimited-Control Operators with Dynamic Prompt Generation*. FSCD 2016 /
  LMCS 13(3:27) 2017. https://arxiv.org/abs/1611.09626
- Pous, Rot. *Companions, Codensity and Causality*. FoSSaCS 2017 / LMCS 2019.
  https://arxiv.org/abs/1712.08526
- Pous, Rot, Turkenburg. *Corecursion Up-to via Causal Transformations*. CMCS 2022.
- Chappe et al. *Choice Trees*. POPL 2023 / JFP 2025. https://arxiv.org/abs/2211.06863
- Sangiorgi. *An Abstract Account of Up-to Techniques for Inductive Behavioural
  Relations*. ISoLA 2024. https://arxiv.org/abs/2412.07351

Predecessor mechanization (LMCS 2019): `git clone https://bitbucket.org/pl-uwr/diacritical.git`
into a scratch directory. Coq 8.6. `Diacritical/Core.v` is the generic progress;
`Lambda/` is the CBV λ-calculus (`Lang/Syntax.v`, `Simulation/Core.v` with the
NF progress, `Simulation/UpToTechniques/*.v` with `ectxr`, `subst_v`, `rename`,
`refl`, `lam`, `redr`, `combo`). Binders use nested datatypes (`Binding/`).
No examples are mechanized.

---

## 4. The objects, in one notation

Fix a complete lattice L and monotone b. Progress `R ↣ S` means `R ⊑ b S`.

**Pous's companion.** `t = ⊔{f | f∘b ⊑ b∘f}`. Compatible, `id, b ⊑ t`,
`t∘t = t`, `gfp b = t ⊥`. Coinduction up to t: `R ⊑ b(t R) ⇒ R ⊑ gfp b`.
Second order: `B g = ⊔{f | f∘b ⊑ b∘g}`, `t = gfp B`, `T` = companion of B;
to show `f ⊑ t` prove `f∘b ⊑ b∘(T f)`, using `id, b, t, f ⊑ T f`,
`T f ∘ T f ⊑ T f`. Respectful and compatible companions coincide (Prop 9.1,
via `b ⊑ t`). Parameterized coinduction: `G_{bt} = bt`; rules INIT, DONE,
UPTO, COIND with `y ⊑ bt(y ⊔ x) ⇒ y ⊑ t x`.

**Schäfer–Smolka tower.** Inductive tower T_b closed under b and arbitrary
infima. `t x = ⊓{y ∈ T | x ⊑ y}`, a closure operator with image T.
Tower induction: P inf-closed and `P(t x) ⇒ P(b(t x))` give `∀x, P(t x)`.
Up-to lemma (Lemma 8): for monotone g, `g ⊑ t ⟺ g∘t ⊑ t ⟺
∀x, g(t x) ⊑ t x → g(b(t x)) ⊑ b(t x)`. Constructive; equals Pous's t.
Parrow–Weber (classical): `t x = ⊓{b^α ⊤ | x ⊑ b^α ⊤}`. Pous's Rocq library
now builds everything on the tower (`tower.v`: `Chain`, `gfp = inf C`,
`coinduction`, `accumulate`, `tower`, `ptower`).

**paco / gpaco.** `G_f x = ν y. f(x ⊔ y)`; accumulate `y ⊑ G(x) ⟺ y ⊑ G(x ⊔ y)`.
gpaco `gpaco clo r rg` separates knowledge already unlocked (r) from
knowledge that must be unlocked by a step (rg). `wcompatible2 clo` is
`clo∘gf ⊑ gf∘gupaco gf clo`, which is just compatibility up to: it only yields
techniques below the ordinary companion. It is *not* the active-only
mechanism (see section 5).

**Diacritical companion (BLP 2019).** Two progresses on L: passive `↣ₚ`
and active `↣ₐ`; similarity is `ν(↣ₚ,↣ₐ)`, the gfp of their meet.
Up-to technique = pair (s, f): s strong (usable after passive), f weak
(active only). Evolutions on `[L→L]`:
- `f ↝ₚ g`: `R ↣ₚ S ⇒ f R ↣ₚ g S`; `f ↝ₐ g` likewise;
- restricted `f ↝ₚ|ₐ g`: `R ↣ₚ R ∧ R ↣ₐ S ⇒ f R ↣ₐ g S`.

(s, f) compatible iff `s ↝ₚ s`, `f ↝ₚ f`, `s ↝ₐ f`, `f ↝ₚ|ₐ f`.
`(u, w) = ⊔` compatible pairs. Facts: `id ⊑ u, w`; idempotent;
`ν ⊑ u R, w R`; `ν = w ⊥` (no analogue for u); `u ⊑ w` (Prop 4.2, via
higher order). Soundness (Thm 3.11): `R ↣ₚ u R ∧ R ↣ₐ w R ⇒ R ⊑ ν`, proved
by showing `w(u R)` is a simulation. Higher order: `(u, w) = ν(⟹ₚ, ⟹ₐ)` on
`L↑ = [L→L]²`; `(U, W)` its companion; Corollary 4.3 is the criterion;
Prop 4.5 lists the algebra. `Uwk(s,f)` is not idempotent (Example 4.6).
Theorem 4.12 recovers composition on the right through `Urc`.
Remark 4.9: Example 3.1's progress includes `R ⊆ S`, so compatibility there is
respectfulness; whether respectful and compatible diacritical companions
coincide is open, because Pous's proof needs `b ⊑ t` and nothing relates
`↣ₚ, ↣ₐ` to u, w.

**The predecessor theory (2016–2019).** Diacritical progress `R ↣ Q, S` with
`R ⊆ Q ⊆ S`; compatibility of *sets* F with a strong subset S. Weak functions
may be used at most once after a passive step. No companion. The 2019 paper
replaces sets with pairs.

---

## 5. What paco's euttG actually does

`theories/Eq/UpToTaus.v` in the paco ITrees:

```
transU := eqit_trans_clo RR true true true true    (* up to eutt *)
transD := eqit_trans_clo RR true true false false  (* up to euttge-like *)
euttVC gH r := gupaco2 (eqit_ RR true true id) transD (transU (r ∪ gH))
euttG rH rL gL gH := gpaco2 (eqit_ RR true true (euttVC gH)) transD (transU rH ∪ rL) gL
```

The active-only behaviour comes from two places. First, `eqit_` takes a
`vclo` parameter applied to the continuations in the Vis rule, and euttG
instantiates it with `euttVC gH`, which allows `transU` (up to eutt).
Second, the slot discipline: `rH` may only be used under `transU`, and only
a visible step moves guarded knowledge into it. The CPP 2020 paper says it
directly: up-to transitivity is sound under a β (visible) guard and unsound
under a τ guard.

The paco Nimp proof (`eval_one_loop`) uses this: after `evis` it rewrites
with `eval_skip`, an eutt fact. The rocq-coinduction version only rewrites
with `tau_euttge` and unfolds instead, because it has no active-only story.
Roger's goal 3 is to give it one.

---

## 6. Active vs. passive: what the literature says, and our candidate

The papers classify clauses by intuition. The one stated criterion is in
Aristizábal et al. (LMCS 2017, §4.2): "A passive transition Σ1 → Σ2 can be
inverted by an up-to technique, which is possible if no new information is
generated between the states Σ1 and Σ2." FSCD 2020 says passive clauses are
"between simulation states which should be considered equal".

**Clause.** One component of the progress functor: a guard on the shape of
the pair (usually the left term), a successor map, a target (Q passive or S
active), possibly with existential witnesses on the right. Formally
`b(S) = ⋂_c {x | guard_c(x) ⇒ succ_c(x) ⊆ S}`.

- λ value clause: guard `t₁ = v₁`, obligation `∃v₂, t₂ →* v₂`,
  successors `{(v₁ z, v₂ z)}`, target Q.
- itrees `eqitF`: rules Ret (no successors), Tau/Tau (successor `(t₁, t₂)`),
  Vis (successors `{(k₁ v, k₂ v)}`); TauL/TauR are inductive and never touch
  the argument, so they live inside one step.

**Candidate predicate.** Clause c is passive for technique f iff for every
x satisfying guard_c, `succ_c(x) ⊆ f({x})`. Then allowing f after c is
unsound as soon as some candidate R inside the guard is not in the gfp,
since `R ↣_c f(R)` holds for free. It matches the paper on every clause
checked:

| clause | technique | inverted? | paper's class |
|---|---|---|---|
| λ value, `(v₁ z, v₂ z)` | ectx (context `□ z`) | yes | passive |
| λ reduction | red | no (red cannot go backwards) | active |
| λ open-stuck | ectx/subst | no | active |
| itrees Tau/Tau | up-to-eutt | yes (strips the Tau) | passive (in euttG) |
| itrees Vis | up-to-eutt | no | active |

**Correction (2026-12-15).** The universal form above is too strong. Weak
CCS: up-to-≈ after a τ-step is unsound (R = {(τ.a, 0)}: τ.a → a and
a ≈ τ.a R 0 ≈ 0), yet the τ-clause is not inverted for every pair, only for
≈-invisible steps. The workable shape is existential: some candidate R inside
the guard with R ⊄ gfp and succ_c(R) ⊆ f(R).

**Roger's direction: passivity as absence of distinction.** Fix the
equivalence E (e.g. eutt). Observing the head of the left element should
narrow the set of its possible E-partners. A left Vis forces partners of the
shape Tau* Vis, so the Vis clause distinguishes and is active wrt E. A left
Tau tells nothing about partners, so it is passive. To encode: for clause c,
c is E-passive iff ⋃_{x ∈ guard_c} E[x] is everything, or, for one-successor
clauses, iff each step stays inside an E-class (x E succ(x), as Tau t E t).
For the technique "up to E" this coincides with the inversion predicate.
Test case to settle: the λ value clause rules out divergent and open-stuck
partners, so it distinguishes wrt ≈, yet BLP mark it passive. Its passivity
comes from the technique (ectx inverts the constructive part, "apply to a
fresh z"), not from E. Clauses may split into an observing part
(convergence) and a constructing part (the test); the two notions may be two
kinds of passivity, intrinsic (E-invisible) and technique-relative.

**Weak CCS is essential later (Roger, 2026-12-15).** It is the cleanest
known instance: τ passive, visible active, up-to-≈ (transitivity) sound only
after visible steps (Pous, *New up-to techniques for weak bisimulation*,
TCS 380, 2007; gpaco's β/τ guards). Milner's unique solutions modulo ≈ for
strongly guarded equations should follow as in Schäfer–Smolka Lemma 24;
compare Durier–Hirschkoff–Sangiorgi (CONCUR 2017 / LMCS 2019) on divergence.
Cheap testbed: `wb` in `coinduction-examples/ccs.v`. Strong CCS gives no gain:
all clauses are active, so u = w = t. Note w(≈) = ≈, so c₊ is not ⊑ w.

Consequences to explore. Active/passive is a relation between a clause and
a technique, not a property of the clause. Sufficiency is open: does "no
clause inverted by f" make f usable after it? Related views to compare
against: Danielsson (below the companion ⟺ size-preserving; active ≈
size-decreasing) and Pous–Rot causality.

---

## 7. The old experiment branch (bot-run, Jul–Aug 2026)

Roger's instruction: a fresh start. These results may carry the bot's
perspective. Keep them in mind so as not to try to prove what they refute,
but think outside them. Recover files with `git show experiments/diacritical:theories/<f>.v`.

- `experiments.v`: `B_di` (meet of the two evolution progresses on the pair
  lattice), `compan_gfp : compan == gfp B_di`, so the diacritical companion
  is a gfp on `L↑` and gets tower induction there (`di_chain_ind`, `di_tower`).
  `b_uw := cap (b1 ° u) (b2 ° w)` with `gfp b_uw == gfp (cap b1 b2)` and a
  `di_coinduction` tactic: the passive conjunct of the goal offers u, the
  active conjunct offers w.
- Claimed obstruction: a first-order tower on L cannot host the active law,
  because its premise `R ⊑ b₁ R` is a post-fixpoint condition, not up-closed,
  while chain elements are pre-fixpoints. Second-order works.
- `active_only.v`: `upto_pstep` (up to one passive step) is ⊑ w but not ⊑ t
  of the meet (six-state counterexample); `C0_D0_chain` uses it inside an
  ordinary coinduction through `b_uw`.
- `itree_active_upto.v`: with that file's split `c_p`, up-to-eutt is not ⊑ w,
  due to a head-kind mismatch (`Ret 0` vs `Vis tt k`). `ptower` cannot carry
  a Vis guard as a monotone relativiser.
- `diacritical_tower_example.v`: strong bisimilarity split into `g_p`, `g_a`
  with `di_similarity = eq_itree`; up-to-transitivity certified ⊑ w.

---

## 8. Roger's goals

The question: how does the diacritical companion translate to other
presentations of the companion, above all the tower of Schäfer and Smolka?

1. A comprehensive comparison, in theory and in use, of the diacritical
   companion, Pous's companion and second-order companion, the tower, and
   paco/gpaco.
2. A precise, formal predicate deciding whether a clause is active or passive
   (section 6), replacing the papers' guess-and-check.
3. The diacritical companion as a usable, minimally invasive tool in this
   library that recovers euttG's active-only up-to (section 5), demonstrated
   on a real conditional up-to proof in ITrees, starting from `Nimp.v`.

Steps toward them:

- Mechanize the paper's running example, normal-form bisimilarity for the CBV
  λ-calculus (Examples 2.1, 3.1, 3.7, 3.8, 3.13, 4.6–4.8), on the diacritical
  companion. The mechanization in this project omits it.
- Mechanize ITrees' `eqitF` and its bisimulation with the diacritical
  machinery, separating active and passive responsibilities, and settle the
  split with the predicate of section 6.
- Optional, low priority: the ordinal companion of Parrow–Weber.

---

## 9. Open questions and answers so far (2026-12-15)

1. "Recover wcompat" means euttG's Vis-guarded up-to-eutt, not
   `wcompatible2`. **Yes.**
2. Respectfulness vs. compatibility. **Under discussion.** The λ example needs
   `R ⊆ S` in both progresses (for `lam`, Example 4.8: `R ↣ₚ S` constrains
   only the value pairs of R). Recommendation: bake the inclusion into the λ
   instance (p = p₀ ∧ id, a = a₀ ∧ id), and treat a diacritical Prop 9.1 as a
   research item. Note that `p ⊑ u` fails in general because `p(R)` holds
   vacuously on every non-value pair; it may hold for splits by disjoint
   source shape, which would partly answer Remark 4.9.
3. Home base. **Decided:** this repo, branch `diacritical` (section 2).
4. Binders for the λ mechanization. **Port** the predecessor's nested-datatype
   `Binding/` library (Coq 8.6 → Rocq 9).
5. Old bot results. **Fresh start**, informed by them (section 7).
6. ITrees split (Ret and Tau passive, Vis active?). **Undetermined;** decide it
   by applying the predicate to each clause and each technique.

---

Decided after the first discussion (2026-12-15):

- Layout: `diacritical/` (`-R diacritical Diacritical`) with `companion/`
  (BLP 2019), `progress/` (LMCS 2019 set-based framework), `binding/`,
  `examples/` (shared; key proofs stated twice, once per theory). Later a copy
  `diacritical-monotone/` (`DiacriticalMonotone`) over an abstract `mon b`;
  flag non-endo `mon` problems (projections π₁, π₂ on L↑) instead of working
  around them silently.
- Step 1 states both libraries with progress relations on Pous's
  `CompleteLattice`. Step 2 moves to monotone functions. Key observation for
  step 2: f ↝ₚ|ₐ g ⟺ f ∘ a′ ⊑ a ∘ g with a′ S := ν R. (p R ∧ a S), monotone
  in S, so compatibility of (s, f) is four plain inequalities.
- First, restate the Schäfer–Smolka abstract trio (classical chain property,
  dual companion, finite approximants) on Pous's lattice. Do not port the CCS
  or System F case studies now.
- Stop before the experiments (λ examples, itrees) and report.

## State after the port (2026-12-15, uncommitted on branch `diacritical`)

`make` builds 104 files, axiom-free (Print Assumptions on the main theorems):

- `theories/extra/{classical,dual,approximants}.v` (`Coinduction.extra`):
  Schäfer–Smolka restated on Pous's lattice. Chain double induction,
  `C_b_linear` (x ≤ y ∨ y ≤ b x, from an explicit `xm` hypothesis),
  `tower_classical`; dual tower/companion `l` with Corollary 35; `l == approx`
  for b continuous on approximant families, and `kleene`.
- `theories/diacritical/companion/` (`Diacritical.companion`): BLP 2019 on
  Pous's lattice with progress relations. Added `progress_limit_l'`
  (indexed sup) and `progress_bot`.
- `theories/diacritical/{binding,progress,examples}`: LMCS 2019, ported
  faithfully. Only cosmetic changes plus six explicit `(Inc:=…)` instance
  pins in reduction and `subst_v` statements.
- `theories/diacritical-monotone/` (`DiacriticalMonotone`): same theory over
  `mon L`. `stab p a S := gfp (p ∧ const (a S))`; `r_evolution_iff`;
  higher order via `Bm q r g := sup {f | f ∘ q ≤ r ∘ g}`, `P`, `A` on the
  pair lattice, `compan_gfp : compan p a == gfp (cap P A)`. No non-endo
  issue arose. `Bridge.v`: the two companions coincide (`compan_bridge`),
  di-similarity = gfp (p ∧ a).
- Finding: Prop 4.2 (u ≤ w) has a first-order proof. (u, u ⊔ w) is
  compatible, so u ⊔ w ≤ w (`ucompan_below_wcompan` in DiacriticalMonotone).

## 10. Next step

Confirm with Roger, then: port `Binding/` and the λ syntax and reduction from
the predecessor into this repo, define the passive and active NF progresses
of Example 3.1 as monotone functions on Pous's lattice (with the inclusion),
and state the diacritical companion over them. Then the techniques red, refl,
lam, subst, ectx and their evolutions, then Examples 3.13, 4.7, 4.8 and 4.6.
