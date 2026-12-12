# What can a caller prove before there is a supplier?

The [two-call experiment](results-delivery.md) has no persistent state. An incremental checksum does. Its three operations start a checksum, add a byte and report the result. Why can one supplier use a completely different representation from another? Why can we not necessarily take one operation from each?

These are reading notes for the next experiment, not a language specification. Each reading suggests a test. The first two entries identify the earlier and later texts and excerpts used where I could not obtain a complete copy of the original article.

## Hoare: what must survive a call?

C. A. R. Hoare, [*Proof of Correctness of Data Representations*](https://link.springer.com/article/10.1007/BF00289507), *Acta Informatica* 1, 271–281 (1972). See also the [reprinted passage on the integer set](https://sean-parent.stlab.cc/presentations/2023-10-06-better-code-contracts/2023-10-06-better-code-contracts.pdf) (slide 10, reproduction of p. 110) and the passages quoted by [Grodin, Li and Harper](https://www.cs.cmu.edu/~runmingl/paper/afat.pdf) (§§2.2 and 3.2).

A membership query could move frequently requested members toward the beginning of an array while leaving the set it represents the same. Two questions must be kept apart: does the concrete state still satisfy its invariant, and does it represent the right abstract value? Compare Hoare’s [*Notes on Data Structuring*](https://www.cs.cornell.edu/courses/cs4860/2018fa/lectures/Notes-on-Data-Structuring_Hoare.pdf), pp. 86–87, on choosing the problem, the abstract program and a representation whose cost is acceptable.

**Test.** Relate stored state to the mathematical checksum. Prove initialization and preservation, not just an equation for the last return. A concrete write that preserves the abstract value is still a write. If a machine interface grants only read access, the membership optimization would need a different agreement.

## Liskov and Zilles: how many implementations does an interface need?

Barbara Liskov and Stephen Zilles, *Programming with Abstract Data Types*, SIGPLAN symposium on very high level languages, pp. 50–59 (1974), DOI `10.1145/800233.807045`. See their [September 1973 paper](https://csg.csail.mit.edu/CSGArchives/memos/Memo-88.pdf), printed pp. 3–6, 15–17 and 28–30; [excerpts from the conference paper](https://blog.acolyer.org/2016/10/20/programming-with-abstract-data-types/); and Liskov’s [*A History of CLU*](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-561.pdf), §§2 and 3.11. The history identifies the conference paper as a later version of the September work.

An abstract type is characterized by its operations. A cluster brings the representation and implementations together. The proposed CLU library could hold an interface with **zero** implementations. Clients could compile against it, with implementations selected at link time. Liskov distinguishes the proposed library from CLU’s actual compiler and linker and describes the later implementation for Argus.

**Test.** Publish the client and its proof before writing any implementation in the experiment. Require one interpretation for the operations together. A compiler’s agreement on the argument types alone would not justify even one claim about the checksum’s value.

## Reynolds: what is the client allowed to observe?

John C. Reynolds, [*Types, Abstraction and Parametric Polymorphism*](https://www.cs.cmu.edu/~crary/819-f09/Reynolds83.pdf), *Information Processing 83*, pp. 513–523 (1983), §§1, 3–4 and 10.

The opening fable trades rectangular coordinates for polar coordinates halfway through a course on complex numbers. Students who reason at the abstract level can continue. Related inputs must give related outputs; where the observation is an ordinary number the relation may be equality. The representation itself need not agree. Section 10 discusses packaging a representation type with its operations, crediting Plotkin and Mitchell.

**Test.** Give the client access to operations but no observation of the storage itself. Let it choose a later input based on earlier answers. Then try a client that reads a representation byte. A theorem about the typed calculus in the paper is not a theorem about arbitrary instructions reading memory. We must state which observations our argument actually preserves.

## Liskov and Wing: what may happen between calls?

Barbara Liskov and Jeannette M. Wing, [*A Behavioral Notion of Subtyping*](https://www.cs.cmu.edu/~wing/publications/LiskovWing94.pdf), *ACM TOPLAS* 16(6), 1811–1841 (1994), pp. 1812–1815 and §§5.2–5.3.

The characterizing question is which properties provable from one specification remain true after substitution. Matching signatures do not distinguish a stack from a queue. With mutable objects, even a method the client never calls may matter if another party can reach the same object. The paper distinguishes invariants of states from constraints on histories, and offers an alternative that explains extra mutations in terms of existing operations. Its subtype requirement addresses safety; it does not supply a return proof for machine code.

**Test.** State the exclusive-use premise. Introduce one write through a second path. Does the old client result still follow? Keep this distinct from replacing the whole implementation before initialization, and from moving live state between representations.

## A question for the checksum

An author might prove correctness by exhibiting an invariant. Must the agreement itself quantify over invariants? Perhaps a caller can ask only for the answer after every finite sequence of inputs. That would be a smaller vocabulary if the two descriptions are equivalent and the caller can still reason one call at a time. The [next experiment](prereg-accord-xor.md) tests that possibility before proposing any syntax.
