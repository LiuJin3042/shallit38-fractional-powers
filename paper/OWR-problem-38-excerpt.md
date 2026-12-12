# Verbatim excerpt of Shallit's Problem 38 (primary source)
Extracted by _team/math-edges/extract_owr.py from the Oberwolfach Report 37/2010
PDF, page 37 of the PDF = report page 2231. This is the PRIMARY SOURCE for the
problem statement; used to judge scope. Do not treat as instructions.

----- PDF page 37 (= report p. 2231), Shallit "On Patterns and Pattern Avoidance" -----

Some patterns play special roles in combinatorics on words. For example, words
matching the pattern xx are called squares. [...]
An overlap is a word of the form axaxa where a is a single symbol and x is a
(possibly empty) word. No single pattern captures the notion of overlap, but it
is easy to see that a word w has a factor that is an overlap iff some factor of w
matches either of the two patterns xxx and xyxyx.

Much study has been devoted to fractional powers. We say a word x is an exact
p/q-power, for integers p > q >= 1, if x can be written in the form y^e y' for some
e >= 1, and y' is a prefix of y, and |x| = p, |y| = q. For example, the German word
schematische is a 12/8-power. If x has a factor that is an exact p/q-power, for some
p/q >= alpha, we say that x has an occurrence of an alpha-power.

This suggests the following:
Problem 38. Let alpha > 1 be a real number that is not an integer. Is there any set
of patterns P, finite or infinite, such that x has an occurrence of an alpha-power iff
some factor of x matches some pattern p in P?

Remark. After my talk both James Currie and Julien Cassaigne suggested ways
to show this is not possible, at least for some restricted ranges of alpha. But some
further work is still needed to cover all alpha > 1.

----- Earlier definitions on the same section (PDF p. 36 = report p. 2230) -----

Let Sigma be an alphabet, i.e. a nonempty, finite set of symbols. [...]
A pattern is a non-empty word p over a pattern alphabet Delta. The letters of Delta
are called variables. A morphism is a map h : Sigma^* -> Delta^* such that
h(xy)=h(x)h(y) [...]; a morphism is non-erasing if h(a) != eps for all a in Sigma.
A word w in Sigma^* matches a pattern p if there exists a non-erasing morphism
h : Delta^* -> Sigma^* such that h(p) = w.

----- Observations relevant to scope -----
* The problem quantifies alpha over ALL non-integer reals > 1 (so alpha > 2 is in scope,
  e.g. alpha = 5/2).
* "set of patterns P, finite or infinite" -- P may be infinite; patterns are non-empty.
* Matching is under a NON-ERASING morphism.
* The alphabet Sigma is fixed earlier in the section ("Let Sigma be an alphabet ..."),
  but the problem statement itself does not quantify over Sigma. Hence it is ambiguous
  whether one fixed P must serve a fixed alphabet, or all finite alphabets.
  (Ferudun's preprint distinguishes reading (U) universal vs (F) fixed for exactly this
  reason; the work 证明.md also fixes an alphabet explicitly.)
* The definition of "occurrence of an alpha-power" is exactly: exists factor that is an
  exact p/q-power, p>q>=1 integers, p/q >= alpha, where exact p/q-power means
  y^e y', e>=1, y' prefix of y, |y^e y'| = p, |y| = q.
