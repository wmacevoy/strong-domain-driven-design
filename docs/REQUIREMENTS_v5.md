# Requirements — v5

What must be observably true, and what is not being built. Changes only with the client; a change in
meaning is a new version (`REQUIREMENTS_v5.md`); a spelling or lint fix is not. See
[SE1/R1–R11](https://github.com/wmacevoy/software-engineering/blob/v1.8/guide/04-requirements.md).

Client: Warren MacEvoy, who is also the owner of gosh and of oopc · Date sent: 2026-11-18; v2, 2026-11-21; v3, 2026-12-03; v4, 2026-12-03; v5, 2026-12-04 ·
*Tell us what is wrong with it.*

**v5 (2026-12-04)** No `_checked`. Code that is not proved calls a
domain by the same ABI as proved code, and that ABI is safe for any caller by the types it takes; the
check a weak caller needs is made once, where a strong value is made; `pre` is only in `imp`; a
throw is declared by `THROWS( E, ... )` in the declaration; and `STRONG_CHECK` goes, a proved `noexcept` in its place. It changes the meaning of SHAPE-4 alone, at the client's word
(2026-12-04; queue item 48). Everything else is v4's, unchanged; v4 is kept.

**v4 (2026-12-03)** Claims are claims, and proofs are proofs (the client, 2026-12-03:
"claims are not proofs. claims are claims, proofs are proofs."). Until v4 the glossary called a proof
"claims", so the word meant the opposite of what SE1 means by it. v4 changes only words: the glossary's
*claim*, *proof*, *the audit*, and a *strong domain*; and AUD-1, LRN-1, the agents, the inputs table and the
note on running a proof, where "claims" meant proofs. No requirement's meaning changes. The prover's files and
its C++ words follow in the prover, not here (queue).

**v3 (2026-12-03)** records what the client said that day: this repository is named strong-domains and is
public; a model written from the subject is not a derived work; "domain" means Claim-Boundary Domain; and
the guide moves to v1.8. Each requirement keeps its words and version. v2 is kept.

**v2 (2026-11-21)** changes two requirements' meaning, as the client accepted them: DOM-1 ("accept the
DOM-1 wording"): a program's proofs stand in the program, no longer under `domains/` here; and RED-1
("update RED-1 the same way"): the cases that break them are the program's too. And it
records an answer the client gave the same day (Scope decisions: Lean in gosh's check and CI), and
says where the prover's own suite is now (AUD-1). Everything else is v1's, unchanged; v1 is kept.

**Accepted** by the client, 2026-12-03: v3 ("accept v3"), and v4 ("accept v4"). And v5, 2026-12-04 ("accept v5"), drafted by Claude Opus 5.5 from what the client said that day and from trying it on `hi/`. Written by Claude Fable 5.2 from what the client said on 2026-11-17 and 18, in the
sessions where the spike was made. The client's words are quoted; everything else is the agent's
reading, and is marked *(inferred)* until the client confirms it. The marks are kept, as where each reading came from.

## Glossary

| Term | Meaning |
| ---- | ------- |
| the subject | gosh, the program whose boundaries are being proved. Private. Read by the check as it is committed on a named branch; changed only on its `strong/...` branches |
| domain | a Claim-Boundary Domain: a small precise vocabulary, a boundary, and claims in that vocabulary about that boundary (client, 2026-12-03; [SE1/D15](https://github.com/wmacevoy/software-engineering/blob/v1.8/guide/05-design.md#d15)). Here it is a part of the subject with state of its own, written as a C++ class whose fields are all `private` |
| boundary | the public methods of a domain: the only way in to its state |
| invariant | the claim a domain makes of its state between any two calls: its own `bool invariant() const` |
| model | what the generator writes from a domain's own code: each method as a function, in Lean. Generated, never written by hand *(the client's word, 2026-11-18)* |
| rewrite | the subject's code written again by hand so that the generator can read it. One more text to audit: allowed only until the generator reads the code itself, and always named as one *(inferred)* |
| the generator | `prover/prooc.py`: reads a domain's code, refuses a boundary that leaks, and writes the model and what is owed |
| owed | the one statement generated from a model: no method commits a memory error, every loop ends, and every method leaves the invariant true |
| claim | a statement in a domain's vocabulary about its boundary, that could be false: its invariant, a `CLAIM` (in C++, with `HOLDS` for each thing that must hold), or a law between its methods ([SE1 glossary](https://github.com/wmacevoy/software-engineering/blob/v1.8/GLOSSARY.md)). What is owed is the claims the generator writes for every domain. A claim is not a proof, and says nothing of whether it holds |
| proof | the Lean that shows what is owed and what is claimed, written by a person or an agent. Trusted for nothing: it counts only when the audit accepts it. Until v4, "claims" |
| strong domain | a strong Claim-Boundary Domain: a domain whose claims, and what it owes, are proved. A domain whose claims are not proved can still be used; its claims are then assumptions of its users, named |
| the audit | what is asked of a compiled proof before it counts: a theorem of exactly what is owed, on the standard axioms only, accepted by the kernel when asked again |
| assumption | something the proof rests on and does not show (a K4, [SE1/U4](https://github.com/wmacevoy/software-engineering/blob/v1.8/guide/02-unknowing.md#u4)): named, never silent |
| the product | the bundle a proved domain leaves: hashes of the texts, Lean's version, what the audit found |
| the map | the list of the subject's boundaries: each proved, assumed, or not yet looked at |

## Mission

- **MISSION-1** *(since v1)* *(judged)* "the goal is to learn from proving the boundaries of gosh,
  which might change its shape." *(client, 2026-11-18)* Judge: Warren MacEvoy, on the findings and
  the map, whenever a domain is finished. Veto: a proof that says more than it shows.

## Fundamental shape

Held by: Warren MacEvoy. The holder proposes a change; the client makes it, in a new version.

- **SHAPE-1** *(since v1)* *(judged)* **What is owed comes from the code, and nothing else.** "What
  needs to be proven needs to be derived from the code. Hints on the proof can be guided, but it must
  be automatically auditable against the code." *(client, 2026-11-18)* C++ is the source, and
  `private` is the boundary: "privacy controls boundaries as well, so boundaries are easier to
  reason about." *(client, 2026-11-17)* And the code is the subject's own, where it stands: "the goal is
  the generator can generate the model --- ow the model must be audited each time as well."
  *(client, 2026-11-18)*
- **SHAPE-2** *(since v1)* *(judged)* **The product is the proof.** "the product is the proof."
  *(client, 2026-11-17)* The generator writes what must be proven, "or break[s] on any domain
  boundary break"; it writes nothing that ships.
- **SHAPE-3** *(since v1)* *(judged)* **Security first, correctness second; memory errors by
  domain.** "The goal here is proof of security (first) and proof of correctness (second)."
  "the point is to control memory error by domain, and then the memory error is proved in every
  domain. (except ssh and mosh core in this case, which is exactly where we want it)." *(client,
  2026-11-17)*
- **SHAPE-4** *(since v1; wording since v5)* *(judged)* **Assumptions are named.** "k4: the compiler is correct, the
  machine is correct, it is called correctly. derive: no memory corruptions, it makes correct calls,
  etc." *(client, 2026-11-18)* What is assumed is listed where the proof is, and nothing else is.
  "Called correctly" is assumed only where bytes enter the program. Inside it, what a method
  expects of its caller is said in the code, by the type it takes or by a contract, and is proved:
  "can't that be part of the type? it doesn't have to be checked; it just has to be proven."
  "contracts are proven at compile time - they can be ignored at run time." *(client, 2026-11-18)*
  *(Since v5.)* **Code that is not proved calls a domain by the same ABI as proved code, and the
  ABI is safe for any caller by its types.** An ABI entry takes and gives only strong values (of a
  strong domain's type, whose invariant is proved), values assumed strong (primitives, the standard
  library), and references to them; no raw pointer (a strong window, such as `subarray`, instead);
  it has no `pre`; and its declaration says what it throws: `noexcept` where it throws nothing, and
  otherwise `THROWS( E, ... )` in the same place, naming each exception it may throw and no other
  (`uint32_t least() const THROWS( NoDataException );`). C++ has no such declaration of its own (its
  `throw( E )` was removed in C++17), so `THROWS` is a macro: it expands to a `noexcept( false )` that
  makes the compiler check each name is a type derived from `std::exception`; the lint reads the list;
  and the prover owes that nothing else is thrown. A throw is declared there and nowhere else, and
  when each is thrown is said by the domain's claims. The check a weak caller needs is
  made once, where a strong value is made: its constructor makes the invariant hold, or throws an
  exception it declares. `pre( condition )` is only in `imp`, where every caller is proved: "pre() is
  only in imp, where they can be proven." A relation between arguments that no type carries is a
  declared throw at the ABI and a `pre` in `imp`. `STRONG_CHECK` goes: "yes i think it goes away."
  What would end the process in its place is C++'s own: a throw out of a `noexcept` is
  `std::terminate`. So each `noexcept` is owed a proof that nothing is thrown out of it, and with
  that proof nothing ends the process. An exception a domain throws allocates nothing, so that
  making it cannot throw (a `std::exception` whose `what()` gives a literal); otherwise any throw
  could be a `std::bad_alloc` as well. Where two references may be one object, "hard, but the
  linter can at least find them." *(client, 2026-12-04)* Why: "a real difference is the vanishing of
  _checked. It stopped making sense, and the intermix with constructors was too noisy. I think
  domain abi can only used strong/assumed strong (std, primitive) values and references I think it
  gets the same place as the _checked, without all the duplication and constructor/type
  explosion." "The _checked principle hit the wall at _checked constructor." *(client, 2026-12-04)*
  And the lint holds the ABI to it: each entry with any other type, a `pre`, or a throw not declared
  so is refused; an override of a standard base's method (`what()`) is the standard's interface, and
  is let through *(the agent's proposal, (4); client, 2026-12-04: "yes, that's the rule"; how a throw
  is declared, the proved `noexcept`, and the exception that allocates nothing are the agent's, from
  trying the rule on `hi/`; client, 2026-12-04: "fold 1-3 in"; `THROWS`, the client's: "could it be
  a macro for the linter THROWS(...)?", and "yes." to the agent's form of it)*. And the proving
  enforces it: "the compiler with the prover can. that is the new 'compile' step." *(client,
  2026-11-18)* And where what is proved stands: "strong domains are in the Strong namespace", and
  "the goal is only strong domains (mosh and [ssh] must be weak in the gosh model as a k4)."
  *(client, 2026-11-18; he wrote "scp" and corrected it: "sorry ssh")* Of a domain's own parts, two
  since v5, imp and abi: "only abi can use imp. this simplifies reasoning." *(the same day)*
  *(Until v5, code that is not proved came in only by a `_checked` name, which tested for itself
  and ended the process when a test failed: "add bounded_checked -- this allows ingress into a
  bounded domain -> but creates runtime fails, an unchecked domain can only used _checked versions,
  a compile-time checked domain does not."; "strong domains ... may not call any _checked abi";
  "there could be imp,abi,abi_checked"; "a failed run-time check is a process kill with a single
  caller stack trace (who called this) --- not a catchable exception."; "the point is to make it
  strong, and weak code is evident. any call to _checked better not need it."; "weak domains can
  only call _checked versions, even if those versions cannot fail." (client, 2026-11-18). Superseded
  by the client, 2026-12-04, for the reason above.)* And of what a proof may take as given of the code around it:
  "references are as-if single threaded for the duration of the reference, distinct parameters are
  never aliases"; "the lint step is part of a full compile: c++ compile, lint, prove. add lint
  steps that simplify proving, such as domain boundaries. in the end proofs should only need to
  work out the correctness of a domain." *(client, 2026-11-19)* And of tests when the program runs: "that
  the problem with run-time tests and why we are trying to remove them. 'does not move' is not
  provably testable, almost nothing interesting is ... at run time." And: "no domain structure
  leaves it (no imp reference leaves through abi). no ghosts in the machine to haunt later."
  And of threads: "an instance of a class can be used by as many concurrent threads as useful
  (single owner). this means no writable global state or thread-safe access of global state."
  And of a context that is needed and not handed over: "look at github.com/wmacevoy/retain_recall
  .. not sure how to mix this with domain reasoning -> required context with single owner."
  *(the same day; the agent's answer, which the client had built: a context is a precondition
  kept by scope, the lint follows it up the calls, and what is proved never recalls.)* And of how
  what is proved is read: "write a compile-time test for bottle: for (float maxvalue in
  [0,max_float]) { for (value in [0,max_float]) { ... } it shoud look like C++ code but would be
  impossible to actually run. } this is how invariants should be shown as auditable by humans."
  *(the same day)*
- **SHAPE-5** *(since v1)* *(judged)* **This project learns; gosh decides.** What a proof finds
  about gosh's shape is written here as a finding. A change to gosh's shape for the sake of a proof
  is made in gosh on a branch named `strong/...`: "make changes to gosh in strong/* branch."
  *(client, 2026-11-18)* Such a branch passes gosh's own check before anything is proved of it,
  and whether it becomes gosh's main is the owner's to say, under gosh's own requirements
  *(inferred)*.
- **Foundation:** SE1.8
- **Says no to:** generating C to prove ("The gen would not generate C", client, 2026-11-17);
  trusting the text of a proof because of who or what wrote it; a claim of "proved" with an
  assumption left out.
- **Exceptions:** none.

Judge of each: the holder, when a domain is finished.

## The pain

In the client's words *(2026-11-18; the figures are as the client heard them, and are not checked)*:
"white hat agents can write code at an unauditable pace". "The agents against you means this must be
done, because any flaw will be found and exploited." "A number I heard is now 5 hours between an
exploit being discovered and it being deployed. By next year it will be 1 hour, and the correct
security model is 0 --- nothing is deployed that cannot be proven secure before full contact."

gosh reads bytes from anyone on the Internet, on a machine its user logs in to. Today its
boundaries are tested and fuzzed, and none is proved.

## People this touches

- **The client,** who owns gosh, oopc and this project, and reads every statement that is called proved.
- **gosh's users** (students, on machines they do not administer), who are never in the room: a flaw
  at a boundary is theirs to suffer.
- **gosh's reviewer,** not yet named (gosh's queue), who would read a map and a bundle instead of the code.
- **Agents,** who write proofs, and are trusted for none of them.

## Requirements

- **DOM-1** *(since v2)* Each domain proved stands in its program, beside the class, and is run by
  the program's check; this project's check runs them by its prover. *(client, 2026-11-21: "accept
  the DOM-1 wording"; until v2, *(inferred)*: each domain was named under `domains/` here.)* Each
  is proved with `PROVED` and the domain's name printed, and the model is generated from the
  subject's own file, read where it stands when the check runs (SHAPE-1).
- **DOM-2** *(since v1)* *(inferred)* Where a domain is still a rewrite, the map says so in those
  words, and the rewrite is compared with the subject's own code in the check: the same inputs to
  both, the same answers. Until it is, the map says "a rewrite is proved; that it is gosh's code is
  not shown here". A rewrite is a debt in the queue, not a way of working.
- **DOM-3** *(since v1)* *(inferred)* The check says which commit of the subject it read, and
  whether the subject had changes not committed; the product names the file, its hash and that
  commit. A rewrite names the commit it was written from, and the check says so when the subject's
  file has changed since.
- **RED-1** *(since v2)* For each proved domain, the program's check breaks it in the ways its proof
  is there to prevent, at least one for each thing owed, and sees each proof fail; this project's
  check runs those cases by its prover. *(client, 2026-11-21: "update RED-1 the same way"; until
  v2, *(inferred)*: this project's check broke each model here.)*
- **AUD-1** *(since v1; words since v4)* Proofs that cheat do not count: an axiom of their own, a proof left out, a
  proof by compiled code, a theorem of another statement, a proof the kernel was told not to check.
  Each is refused, and is seen refused. *(This is the prover's own suite, `prover/test_prooc.py`, run by this project's check.)*
- **MAP-1** *(since v1)* *(inferred)* The map lists every boundary of the subject where bytes or
  calls come in from outside it, and for each: proved (and of which model, at which commit), assumed
  (and why), or not yet.
- **LRN-1** *(since v1; words since v4)* *(inferred)* Every domain attempted, proved or not, ends in a finding that
  says what it suggests about the subject's shape, and what it cost: lines of model, lines of
  proof, and how much of the proofs a change to the model made untrue.

## Inputs: absent, late, wrong, lying

| Input | Absent | Late | Wrong | Lying |
| ----- | ------ | ---- | ----- | ----- |
| a model | the check fails, naming it | — | outside the subset, or a leaking boundary: the generator refuses, with the line | an invariant that says too little still proves: the invariant is read by a person (it is a few lines of the C++) |
| a proof | the check fails | — | a proof that does not hold: Lean refuses | made to cheat: the audit refuses (AUD-1) |
| Lean | the check refuses to start, and says where to get it | — | another version than the one pinned: the check refuses to start | a broken kernel: not found here; it is an assumption |
| the generator (oopc) | the check refuses to start | — | a wrong reading of the C++: found only where the comparison reaches | the same |
| the subject's source | the check refuses to start, and says where it looked | — | no longer in the subset: the generator refuses, with the line; a line a red case breaks is gone: that case fails, and says so | changed since a rewrite was written: DOM-3 |

## Operating envelope

- **Scale:** the subject's boundaries: tens, not hundreds *(invented)*. Not designed for a program
  that is not written as domains.
- **Speed:** the check in under 5 minutes on the client's server *(invented)*; one domain's proof in
  under a minute, so that a fix can be proved again in the time it takes to write it.
- **Recovery:** nothing runs. Everything but the sources is rebuilt by the check.
- **Availability, resources, interruption:** not applicable; the check is safe to stop at any instant.

## Security, law, and ethics

- No data about people is collected or kept.
- The subject is private, and is GPL-3.0-or-later (its `LICENSE-GOSH`). A model written from it is not a
  derived work, and may be kept here, in public — client, 2026-12-03: "these are generalizations on
  proving and parsing, not a duplication of concept" (spelling corrected). This replaces v2's rule,
  which was an agent's reading.
- A proof file is a program: Lean runs what it says while checking it. Proofs from a stranger are
  checked in a sandbox, or not at all.
- "Proved" is a strong word. Each use of it here names the model, the statement and the assumptions.

## Assumptions (K4s), read back to the client

- "The compiler is correct, the machine is correct, and the domain is called correctly." — the
  client's own, 2026-11-18; and the same day, of the third: it is to be proved, not assumed
  (SHAPE-4). It is still assumed wherever a caller is not yet a proved domain: the map says where.
- "all const references are const for the lifetime of their use in state and memory (.c_str() on
  a const string ref will return the same pointer for the entire method call)." "all references
  not declared volatile are changed only by the method at hand." "the burden of proof moves to the
  caller." — the client's own, 2026-11-18. *(The agent's reading: a method is proved as if nothing
  else touches what it is handed while it runs. That is false where two arguments are the same
  object, where another thread or a signal handler writes, and where the method calls out to code
  that holds another reference; in each, it is the caller that owes that it is not so.)*
- "We're assuming every part of a program is either a proved domain or on the list of what is
  assumed, since a memory error anywhere else goes past `private`. True?" — not yet answered.
- "We're assuming the generator's reading of C++ may be trusted where the comparison has reached,
  until it is itself proved or replaced. True?" — not yet answered.
- "We're assuming Lean's kernel, its library and its three standard axioms. True?" — not yet answered.
- "We're assuming a model may be gosh's code written again in the subset, rather than gosh's code
  itself, for as long as this project is learning. True?" — answered, 2026-11-18: no. "the goal is
  the generator can generate the model --- ow the model must be audited each time as well."
- "We're assuming a class means alone what it means in its file: the generator reads the class's
  own text with only the standard headers before it. True?" — not yet answered.
- "We're assuming a class of gosh's that says no invariant claims nothing of its state, since it
  cannot be changed from here. True?" — not yet answered.

## Scope decisions

- **Lean is part of gosh's check and CI** (client, 2026-11-21: "the proofs and prover should be
  here, next to tests"; the check runs them "when the tools are there"; and of CI, not to install
  Lean "every time": "set up the image in strong-domains"). This project owns the prover's tools and
  the image a program's CI runs its proofs in.

- The subject is gosh alone — the mission names it.
- Lean 4, one pinned version — the spike used it, and its checker ships with it. *(inferred)*
- The generator lives in this project, in `prover/` — client, 2026-11-19 ("move the proof project to the strong-domain-driven-design project where you can commit and push as you see fit (private repo)"). Until then it was a subproject, oopc's (client, 2026-11-18).

- **gosh's boundaries may be public here**, the map of what is not proved among them — client, 2026-12-03: "yes,
  public is ok".

## Non-goals

- Not changing gosh's main from this work: only its `strong/...` branches — SHAPE-5.
- Not proving ssh, mosh's core, the cipher or the kernel — they are assumed, and that is "exactly
  where we want it" (client, 2026-11-17).
- Not a verifier for C++ in general — only for code written as domains, in the subset.
- Not proving the compiler or the machine — SHAPE-4.

## Not yet answered

Guesses nobody has agreed to.

- Does a proved model replace the subject's code, so that gosh ships what was proved? — the client.
- ~~When is oopc's branch pushed, and under what licence?~~ — answered by the client, 2026-11-19: the
  generator is moved here; oopc is not pushed ("do not push oopc", 2026-11-18).
- Is this repository hosted, and where? — answered by the client, 2026-11-18: "yes, make the
  private repo"; and 2026-12-03: "changed to public". It is public, on GitHub, as strong-domains.
- Which boundary of gosh is next? — the client, from the map.

## Deferred

- Not yet: `bounded<a,b,type>`, an integer of `type` from `a` to `b`, both included ("i think it
  would be [a,b] --- ow int64_t is not representable as bounded_int64_t"; "bounded<a,b,type> fixes
  all integer types", client, 2026-11-18), and `subarray<type,size>`, a window on an array ("up to
  (hard part) memory safety", the same day). Each makes a class of its own unnecessary in a proof;
  whoever makes one owes that it is in range — queue items 18 and 19. *(Both are on gosh's `strong/main` and
  known to the generator, in review; they stay here until the client accepts them.)*
- Not yet: calls from one domain to another, so "it makes correct calls" cannot be derived — the
  generator refuses calls; it is the next piece of the generator.
- Not yet: a proof that the generator reads C++ rightly — it is tested by comparison only.
- Not yet: CI — the check needs Lean (3 GB) and a submodule commit that is not on GitHub.
