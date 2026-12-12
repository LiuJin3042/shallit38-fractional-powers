import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup

/-!
# Fractional powers and nonerasing pattern languages

Main theorems: Circular.fixed, Circular.fixed_no, Circular.fixed_finite and
Circular.universal. SourceAudit.Original repeats the formulation using powers
and a prefix, and SourceAudit.bridge proves the equivalence with periods.
The last section also treats infinite and empty target alphabets.
For the binary cases compare Ferudun §§4–5. Here mu and sigma give a
uniform length-14 construction for the upper range of fractional parts.

## Part I. Below exponent two over at least three letters

Shallit, Oberwolfach Report 37/2010, Problem 38, fixed alphabets.
Theorem `ferudun_window` treats the open range in A. Ferudun (2026),
https://doi.org/10.5281/zenodo.23486814. Theorem `above` rules out
arbitrary pattern alphabets above the threshold. Theorem `classification`
also supplies the two-pattern characterization at and below the threshold.

The main construction is `liftGap` → `witnesses` → `ternary`.
The false branch of `code` is Leech's uniform substitution. In the true
branch the third image has length 31. All local checks use kernel reduction.
No generated file, external library of words or numerical oracle is needed.

## Local certificates for the two ternary substitutions
The decoders are just witnesses. Their correctness is checked below. -/
namespace Shallit
inductive T where
  | A | B | C
  deriving DecidableEq, Repr
open T
abbrev Word := List T
def code : Bool → T → Word
  | _, A => [A, B, C, B, A, C, B, C, A, B, C, B, A]
  | _, B => [B, C, A, C, B, A, C, A, B, C, A, C, B]
  | false, C => [C, A, B, A, C, B, A, B, C, A, B, A, C]
  | true, C => [C, A, B, A, C, B, A, B, C, A, C, B, C, A, B, C, B, A, C, B, C, A, C, B, A, B, C, A, B, A, C]
def readL : Word → T × Nat
  | A :: A :: _ => (A, 12)
  | A :: B :: A :: C :: A :: _ => (C, 9)
  | A :: B :: A :: C :: B :: A :: _ => (C, 1)
  | A :: B :: A :: C :: B :: C :: _ => (C, 9)
  | A :: B :: A :: C :: C :: _ => (C, 9)
  | A :: B :: C :: A :: B :: _ => (C, 6)
  | A :: B :: C :: A :: C :: B :: A :: B :: _ => (B, 7)
  | A :: B :: C :: A :: C :: B :: A :: C :: _ => (A, 12)
  | A :: B :: C :: A :: C :: B :: B :: _ => (B, 7)
  | A :: B :: C :: A :: C :: B :: C :: _ => (B, 7)
  | A :: B :: C :: B :: A :: A :: _ => (A, 8)
  | A :: B :: C :: B :: A :: B :: _ => (A, 8)
  | A :: B :: C :: B :: A :: C :: A :: _ => (A, 8)
  | A :: B :: C :: B :: A :: C :: B :: _ => (A, 0)
  | A :: C :: A :: B :: A :: _ => (A, 12)
  | A :: C :: A :: B :: C :: A :: _ => (B, 5)
  | A :: C :: A :: B :: C :: B :: _ => (C, 11)
  | A :: C :: B :: A :: B :: C :: A :: _ => (C, 3)
  | A :: C :: B :: A :: B :: C :: B :: _ => (B, 10)
  | A :: C :: B :: A :: C :: _ => (B, 2)
  | A :: C :: B :: B :: _ => (B, 10)
  | A :: C :: B :: C :: A :: B :: A :: _ => (B, 10)
  | A :: C :: B :: C :: A :: B :: C :: _ => (A, 4)
  | A :: C :: B :: C :: A :: C :: _ => (C, 11)
  | A :: C :: C :: _ => (C, 11)
  | B :: A :: A :: _ => (A, 11)
  | B :: A :: B :: C :: A :: B :: _ => (C, 5)
  | B :: A :: B :: C :: A :: C :: _ => (A, 11)
  | B :: A :: B :: C :: B :: _ => (B, 12)
  | B :: A :: C :: A :: B :: A :: _ => (A, 11)
  | B :: A :: C :: A :: B :: C :: A :: _ => (B, 4)
  | B :: A :: C :: A :: B :: C :: B :: _ => (C, 10)
  | B :: A :: C :: B :: A :: _ => (C, 2)
  | B :: A :: C :: B :: C :: A :: B :: _ => (A, 3)
  | B :: A :: C :: B :: C :: A :: C :: _ => (C, 10)
  | B :: A :: C :: C :: _ => (C, 10)
  | B :: B :: _ => (B, 12)
  | B :: C :: A :: B :: A :: C :: A :: _ => (C, 7)
  | B :: C :: A :: B :: A :: C :: B :: A :: _ => (B, 12)
  | B :: C :: A :: B :: A :: C :: B :: C :: _ => (C, 7)
  | B :: C :: A :: B :: A :: C :: C :: _ => (C, 7)
  | B :: C :: A :: B :: C :: _ => (A, 6)
  | B :: C :: A :: C :: B :: A :: B :: _ => (B, 8)
  | B :: C :: A :: C :: B :: A :: C :: _ => (B, 0)
  | B :: C :: A :: C :: B :: B :: _ => (B, 8)
  | B :: C :: A :: C :: B :: C :: _ => (B, 8)
  | B :: C :: B :: A :: A :: _ => (A, 9)
  | B :: C :: B :: A :: B :: _ => (A, 9)
  | B :: C :: B :: A :: C :: A :: _ => (A, 9)
  | B :: C :: B :: A :: C :: B :: _ => (A, 1)
  | C :: A :: B :: A :: C :: A :: _ => (C, 8)
  | C :: A :: B :: A :: C :: B :: A :: _ => (C, 0)
  | C :: A :: B :: A :: C :: B :: C :: _ => (C, 8)
  | C :: A :: B :: A :: C :: C :: _ => (C, 8)
  | C :: A :: B :: C :: A :: _ => (B, 6)
  | C :: A :: B :: C :: B :: A :: A :: _ => (A, 7)
  | C :: A :: B :: C :: B :: A :: B :: _ => (A, 7)
  | C :: A :: B :: C :: B :: A :: C :: A :: _ => (A, 7)
  | C :: A :: B :: C :: B :: A :: C :: B :: _ => (C, 12)
  | C :: A :: C :: B :: A :: B :: _ => (B, 9)
  | C :: A :: C :: B :: A :: C :: _ => (B, 1)
  | C :: A :: C :: B :: B :: _ => (B, 9)
  | C :: A :: C :: B :: C :: _ => (B, 9)
  | C :: B :: A :: A :: _ => (A, 10)
  | C :: B :: A :: B :: C :: A :: B :: _ => (C, 4)
  | C :: B :: A :: B :: C :: A :: C :: _ => (A, 10)
  | C :: B :: A :: B :: C :: B :: _ => (B, 11)
  | C :: B :: A :: C :: A :: B :: A :: _ => (A, 10)
  | C :: B :: A :: C :: A :: B :: C :: _ => (B, 3)
  | C :: B :: A :: C :: B :: _ => (A, 2)
  | C :: B :: B :: _ => (B, 11)
  | C :: B :: C :: A :: B :: A :: _ => (B, 11)
  | C :: B :: C :: A :: B :: C :: _ => (A, 5)
  | C :: B :: C :: A :: C :: _ => (C, 12)
  | C :: C :: _ => (C, 12)
  | _ => (A, 0)
def readF : Word → T × Nat
  | A :: A :: _ => (A, 12)
  | A :: B :: A :: C :: A :: _ => (C, 27)
  | A :: B :: A :: C :: B :: A :: _ => (C, 1)
  | A :: B :: A :: C :: B :: C :: _ => (C, 27)
  | A :: B :: A :: C :: C :: _ => (C, 27)
  | A :: B :: C :: A :: B :: _ => (C, 24)
  | A :: B :: C :: A :: C :: B :: A :: B :: _ => (B, 7)
  | A :: B :: C :: A :: C :: B :: A :: C :: _ => (A, 12)
  | A :: B :: C :: A :: C :: B :: B :: _ => (B, 7)
  | A :: B :: C :: A :: C :: B :: C :: A :: B :: A :: _ => (B, 7)
  | A :: B :: C :: A :: C :: B :: C :: A :: B :: C :: _ => (C, 6)
  | A :: B :: C :: B :: A :: A :: _ => (A, 8)
  | A :: B :: C :: B :: A :: B :: _ => (A, 8)
  | A :: B :: C :: B :: A :: C :: A :: _ => (A, 8)
  | A :: B :: C :: B :: A :: C :: B :: C :: A :: B :: _ => (A, 0)
  | A :: B :: C :: B :: A :: C :: B :: C :: A :: C :: _ => (C, 13)
  | A :: C :: A :: B :: A :: _ => (A, 12)
  | A :: C :: A :: B :: C :: A :: _ => (B, 5)
  | A :: C :: A :: B :: C :: B :: _ => (C, 29)
  | A :: C :: B :: A :: B :: C :: A :: B :: _ => (C, 21)
  | A :: C :: B :: A :: B :: C :: A :: C :: _ => (C, 3)
  | A :: C :: B :: A :: B :: C :: B :: _ => (B, 10)
  | A :: C :: B :: A :: C :: _ => (B, 2)
  | A :: C :: B :: B :: _ => (B, 10)
  | A :: C :: B :: C :: A :: B :: A :: _ => (B, 10)
  | A :: C :: B :: C :: A :: B :: C :: B :: A :: A :: _ => (A, 4)
  | A :: C :: B :: C :: A :: B :: C :: B :: A :: B :: _ => (A, 4)
  | A :: C :: B :: C :: A :: B :: C :: B :: A :: C :: A :: _ => (A, 4)
  | A :: C :: B :: C :: A :: B :: C :: B :: A :: C :: B :: _ => (C, 9)
  | A :: C :: B :: C :: A :: C :: B :: A :: B :: _ => (C, 17)
  | A :: C :: B :: C :: A :: C :: B :: A :: C :: _ => (C, 29)
  | A :: C :: C :: _ => (C, 29)
  | B :: A :: A :: _ => (A, 11)
  | B :: A :: B :: C :: A :: B :: _ => (C, 23)
  | B :: A :: B :: C :: A :: C :: B :: A :: _ => (A, 11)
  | B :: A :: B :: C :: A :: C :: B :: C :: _ => (C, 5)
  | B :: A :: B :: C :: B :: _ => (B, 12)
  | B :: A :: C :: A :: B :: A :: _ => (A, 11)
  | B :: A :: C :: A :: B :: C :: A :: _ => (B, 4)
  | B :: A :: C :: A :: B :: C :: B :: _ => (C, 28)
  | B :: A :: C :: B :: A :: _ => (C, 2)
  | B :: A :: C :: B :: C :: A :: B :: _ => (A, 3)
  | B :: A :: C :: B :: C :: A :: C :: B :: A :: B :: _ => (C, 16)
  | B :: A :: C :: B :: C :: A :: C :: B :: A :: C :: _ => (C, 28)
  | B :: A :: C :: C :: _ => (C, 28)
  | B :: B :: _ => (B, 12)
  | B :: C :: A :: B :: A :: C :: A :: _ => (C, 25)
  | B :: C :: A :: B :: A :: C :: B :: A :: _ => (B, 12)
  | B :: C :: A :: B :: A :: C :: B :: C :: _ => (C, 25)
  | B :: C :: A :: B :: A :: C :: C :: _ => (C, 25)
  | B :: C :: A :: B :: C :: B :: A :: A :: _ => (A, 6)
  | B :: C :: A :: B :: C :: B :: A :: B :: _ => (A, 6)
  | B :: C :: A :: B :: C :: B :: A :: C :: A :: _ => (A, 6)
  | B :: C :: A :: B :: C :: B :: A :: C :: B :: _ => (C, 11)
  | B :: C :: A :: C :: B :: A :: B :: C :: A :: _ => (C, 19)
  | B :: C :: A :: C :: B :: A :: B :: C :: B :: _ => (B, 8)
  | B :: C :: A :: C :: B :: A :: C :: _ => (B, 0)
  | B :: C :: A :: C :: B :: B :: _ => (B, 8)
  | B :: C :: A :: C :: B :: C :: A :: B :: A :: _ => (B, 8)
  | B :: C :: A :: C :: B :: C :: A :: B :: C :: _ => (C, 7)
  | B :: C :: B :: A :: A :: _ => (A, 9)
  | B :: C :: B :: A :: B :: _ => (A, 9)
  | B :: C :: B :: A :: C :: A :: _ => (A, 9)
  | B :: C :: B :: A :: C :: B :: C :: A :: B :: _ => (A, 1)
  | B :: C :: B :: A :: C :: B :: C :: A :: C :: _ => (C, 14)
  | C :: A :: B :: A :: C :: A :: _ => (C, 26)
  | C :: A :: B :: A :: C :: B :: A :: _ => (C, 0)
  | C :: A :: B :: A :: C :: B :: C :: _ => (C, 26)
  | C :: A :: B :: A :: C :: C :: _ => (C, 26)
  | C :: A :: B :: C :: A :: _ => (B, 6)
  | C :: A :: B :: C :: B :: A :: A :: _ => (A, 7)
  | C :: A :: B :: C :: B :: A :: B :: _ => (A, 7)
  | C :: A :: B :: C :: B :: A :: C :: A :: _ => (A, 7)
  | C :: A :: B :: C :: B :: A :: C :: B :: C :: A :: B :: _ => (C, 30)
  | C :: A :: B :: C :: B :: A :: C :: B :: C :: A :: C :: _ => (C, 12)
  | C :: A :: C :: B :: A :: B :: C :: A :: _ => (C, 20)
  | C :: A :: C :: B :: A :: B :: C :: B :: _ => (B, 9)
  | C :: A :: C :: B :: A :: C :: _ => (B, 1)
  | C :: A :: C :: B :: B :: _ => (B, 9)
  | C :: A :: C :: B :: C :: A :: B :: A :: _ => (B, 9)
  | C :: A :: C :: B :: C :: A :: B :: C :: _ => (C, 8)
  | C :: B :: A :: A :: _ => (A, 10)
  | C :: B :: A :: B :: C :: A :: B :: _ => (C, 22)
  | C :: B :: A :: B :: C :: A :: C :: B :: A :: _ => (A, 10)
  | C :: B :: A :: B :: C :: A :: C :: B :: C :: _ => (C, 4)
  | C :: B :: A :: B :: C :: B :: _ => (B, 11)
  | C :: B :: A :: C :: A :: B :: A :: _ => (A, 10)
  | C :: B :: A :: C :: A :: B :: C :: _ => (B, 3)
  | C :: B :: A :: C :: B :: C :: A :: B :: _ => (A, 2)
  | C :: B :: A :: C :: B :: C :: A :: C :: _ => (C, 15)
  | C :: B :: B :: _ => (B, 11)
  | C :: B :: C :: A :: B :: A :: _ => (B, 11)
  | C :: B :: C :: A :: B :: C :: B :: A :: A :: _ => (A, 5)
  | C :: B :: C :: A :: B :: C :: B :: A :: B :: _ => (A, 5)
  | C :: B :: C :: A :: B :: C :: B :: A :: C :: A :: _ => (A, 5)
  | C :: B :: C :: A :: B :: C :: B :: A :: C :: B :: _ => (C, 10)
  | C :: B :: C :: A :: C :: B :: A :: B :: _ => (C, 18)
  | C :: B :: C :: A :: C :: B :: A :: C :: _ => (C, 30)
  | C :: C :: _ => (C, 30)
  | _ => (A, 0)
def readCode (b : Bool) := if b then readF else readL

def localTest (b : Bool) (a c e : T) : Bool :=
  (List.range (code b a).length).all fun i =>
    let v := (code b a ++ code b c ++ code b e).drop i
    decide (readCode b (v.take 11) = (a,i)) &&
      (List.range 11).all fun d =>
        decide (d = 0 ∨ v.take d ≠ (v.drop d).take d)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
theorem local_ok (b : Bool) (a c e : T) (ac : a ≠ c) (ce : c ≠ e) :
    localTest b a c e = true := by
  cases b <;> cases a <;> cases c <;> cases e <;> first | contradiction | decide +kernel

theorem bounds (b : Bool) (a : T) :
    13 ≤ (code b a).length ∧ (code b a).length ≤ (if b then 31 else 13) := by
  cases b <;> cases a <;> decide

theorem starts (b : Bool) (a : T) : (code b a).head? = some a := by
  cases b <;> cases a <;> rfl

theorem uniform (a : T) : (code false a).length = 13 := by cases a <;> rfl

theorem cost (a : T) : ((code false a).flatMap (code true)).length ≤ 260 := by
  cases a <;> decide +kernel
end Shallit




namespace Shallit
open T
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
abbrev enc (b : Bool) (s : Word) := s.flatMap (code b)
abbrev dbl (u : Word) := u ++ u

/-- In two copies of u, any match at a distance other than |u|
leaves at least 1/K of that distance unmatched. -/
def Gap (K : Nat) (u : Word) : Prop :=
  ∀ i j l : Nat, i < j → j + l ≤ (dbl u).length → j ≠ i + u.length →
    ((dbl u).drop i).take l = ((dbl u).drop j).take l →
    j - i ≤ K * (j - i - l)

theorem adjacent {u : Word} {K : Nat} (g : Gap K u) (hu : 2 ≤ u.length)
    {i : Nat} {a c : T} {t : Word} (h : (dbl u).drop i = a :: c :: t) : a ≠ c := by
  intro hac
  subst c
  have hh := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at hh
  have he : ((dbl u).drop i).take 1 = ((dbl u).drop (i+1)).take 1 := by
    rw [← List.drop_drop, h]; rfl
  have q := g i (i+1) 1 (by omega) (by omega) (by omega) he
  simp at q

def other : T → T
  | A => B
  | B => A
  | C => A

theorem other_ne (a : T) : a ≠ other a := by cases a <;> decide

theorem context3 {u : Word} {K : Nat} (g : Gap K u) (hu : 2 ≤ u.length)
    (b : Bool) {i o : Nat} {a : T} {t : Word} (h : (dbl u).drop i = a :: t)
    (ho : o < (code b a).length) :
    ∃ c e, a ≠ c ∧ c ≠ e ∧ ∀ m, m ≤ 20 → m ≤ ((enc b (a :: t)).drop o).length →
      ((enc b (a :: t)).drop o).take m =
      ((code b a ++ code b c ++ code b e).drop o).take m := by
  cases t with
  | nil =>
    refine ⟨other a, other (other a), other_ne _, other_ne _, ?_⟩
    intro m _ hm
    simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil] at *
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt ho),
        List.take_append_of_le_length hm]
  | cons c t =>
    have ac := adjacent g hu h
    cases t with
    | nil =>
      refine ⟨c, other c, ac, other_ne _, ?_⟩
      intro m _ hm
      simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil] at *
      rw [List.drop_append_of_le_length (by simp; omega : o ≤ (code b a ++ code b c).length),
          List.take_append_of_le_length hm]
    | cons e t =>
      have hc : (dbl u).drop (i+1) = c :: e :: t := by rw [← List.drop_drop, h]; rfl
      refine ⟨c, e, ac, adjacent g hu hc, ?_⟩
      intro m hm _
      have lo := (bounds b c).1
      have lp := (bounds b e).1
      have he : o ≤ (code b a ++ code b c ++ code b e).length := by simp; omega
      simp only [enc, List.flatMap_cons, ← List.append_assoc]
      rw [List.drop_append_of_le_length he, List.take_append_of_le_length (by simp; omega)]

theorem localInfo {u : Word} {K : Nat} (g : Gap K u) (hu : 2 ≤ u.length)
    (b : Bool) {i o : Nat} {a : T} {t : Word} (h : (dbl u).drop i = a :: t)
    (ho : o < (code b a).length) :
    let v := (enc b (a :: t)).drop o
    (11 ≤ v.length → readCode b (v.take 11) = (a,o)) ∧
    ∀ d, 0 < d → d < 11 → 2*d ≤ v.length → v.take d ≠ (v.drop d).take d := by
  obtain ⟨c,e,hac,hce,hh⟩ := context3 g hu b h ho
  have htest := local_ok b a c e hac hce
  unfold localTest at htest
  have ok := List.all_eq_true.mp htest o (List.mem_range.mpr ho)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
  constructor
  · intro hm
    rw [hh 11 (by decide) hm]
    exact ok.1
  · intro d hd hd' hl he
    have eq := congrArg (List.drop d) (hh (d+d) (by omega) (by omega))
    rw [List.drop_take, List.drop_take, Nat.add_sub_cancel_left] at eq
    apply (ok.2 d hd').resolve_left (by omega)
    rw [← hh d (by omega) (by omega), ← eq]
    exact he

def pos (b : Bool) (w : Word) (i : Nat) := (enc b (w.take i)).length

theorem pos_add (b : Bool) (w : Word) (i j : Nat) :
    pos b w (i+j) = pos b w i + (enc b ((w.drop i).take j)).length := by
  simp only [pos, enc, List.take_add, List.flatMap_append, List.length_append]

theorem skip (b : Bool) (w : Word) (i o : Nat) :
    (enc b w).drop (pos b w i + o) = (enc b (w.drop i)).drop o := by
  have h : (enc b w).drop (pos b w i) = enc b (w.drop i) := by
    have eq : enc b w = enc b (w.take i) ++ enc b (w.drop i) := by
      rw [← List.flatMap_append, List.take_append_drop]
    conv => lhs; arg 2; rw [eq]
    exact List.drop_left
  rw [← List.drop_drop, h]

theorem locate (b : Bool) (w : Word) (p : Nat) (hp : p < (enc b w).length) :
    ∃ i o a t, w.drop i = a :: t ∧ o < (code b a).length ∧ p = pos b w i + o := by
  induction w generalizing p with
  | nil => simp [enc] at hp
  | cons a w ih =>
    by_cases h : p < (code b a).length
    · exact ⟨0,p,a,w,rfl,h,by simp [pos, enc]⟩
    · simp only [enc, List.flatMap_cons, List.length_append] at hp
      obtain ⟨i,o,c,t,hc,ho,he⟩ := ih (p - (code b a).length) (by unfold enc; omega)
      exact ⟨i+1,o,c,t,by simpa using hc,ho,by
        simp only [pos, List.take_succ_cons, enc, List.flatMap_cons, List.length_append] at *
        omega⟩


/-- A common prefix of two aligned images is covered by the
image of a common prefix, rounding the last partial block up. -/
theorem pull (b : Bool) (s t : Word) (l : Nat) (hl : l ≤ (enc b t).length)
    (h : (enc b s).take l = (enc b t).take l) :
    ∃ m, m ≤ t.length ∧ s.take m = t.take m ∧ l ≤ (enc b (s.take m)).length := by
  induction t generalizing s l with
  | nil =>
    simp [enc] at hl
    exact ⟨0, by simp [hl]⟩
  | cons a t ih =>
    by_cases hz : l = 0
    · exact ⟨0, by simp [hz]⟩
    have he := congrArg List.head? h
    simp only [List.head?_take, ite_eq_right hz] at he
    cases s with
    | nil =>
      simp [enc, List.head?_append, starts] at he
    | cons c s =>
      have ca : c = a := by
        simpa [enc, List.head?_append, starts] using he
      subst c
      simp only [enc, List.flatMap_cons, List.length_append] at hl
      have eq := congrArg (List.drop (code b a).length) h
      simp only [List.drop_take, enc, List.flatMap_cons, List.drop_left] at eq
      obtain ⟨m, hm, ha, hb⟩ := ih s (l - (code b a).length) (by unfold enc; omega) eq
      refine ⟨m+1, by simp [hm], by simp [ha], ?_⟩
      simp only [List.take_succ_cons, enc, List.flatMap_cons, List.length_append] at *
      omega

theorem lenBounds (b : Bool) (s : Word) :
    13 * s.length ≤ (enc b s).length ∧ (enc b s).length ≤ (if b then 31 else 13) * s.length := by
  induction s with
  | nil => simp [enc]
  | cons a t ih =>
    have h := bounds b a
    cases b <;> simp only [enc, List.flatMap_cons, List.length_cons, List.length_append,
      Bool.false_eq_true, ite_false, ite_true] at * <;> omega

theorem dist (b : Bool) (s : Word) {i j : Nat} (hij : i ≤ j) (hj : j ≤ s.length) :
    pos b s i + 13 * (j-i) ≤ pos b s j ∧
    pos b s j ≤ pos b s i + (if b then 31 else 13) * (j-i) := by
  have e := pos_add b s i (j-i)
  rw [Nat.add_sub_of_le hij] at e
  have h := lenBounds b ((s.drop i).take (j-i))
  simp only [List.length_take, List.length_drop, Nat.min_eq_left (by omega : j-i ≤ s.length-i)] at h
  omega

theorem one_cycle (b : Bool) (s : Word) {i : Nat} (hi : i ≤ s.length) :
    pos b (dbl s) (i+s.length) = pos b (dbl s) i + (enc b s).length := by
  unfold pos dbl enc
  rw [List.take_append_of_le_length hi, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel, List.flatMap_append, List.length_append, Nat.add_comm]

theorem liftGap (b : Bool) (u : Word) (hu : 2 ≤ u.length) (g : Gap 11 u) :
    Gap (if b then 27 else 11) (enc b u) := by
  intro p q l hpq hq hne matchEq
  have ed : dbl (enc b u) = enc b (dbl u) := List.flatMap_append.symm
  rw [ed] at matchEq hq
  by_cases short : l < 11
  · have lt : l < q-p := by
      apply Classical.byContradiction; intro h
      obtain ⟨i,o,a,t,ht,ho,pe⟩ := locate b (dbl u) p (by omega)
      have hloc := (localInfo g hu b ht ho).2
      have skipEq := skip b (dbl u) i o
      rw [ht, ← pe] at skipEq
      rw [← skipEq] at hloc
      have eq := congrArg (List.take (q-p)) matchEq
      simp only [List.take_take, Nat.min_eq_left (by omega : q-p ≤ l)] at eq
      apply hloc (q-p) (by omega) (by omega) (by rw [List.length_drop]; omega)
      rw [List.drop_drop, Nat.add_sub_of_le (by omega : p ≤ q)]
      exact eq
    cases b <;> simp <;> omega
  obtain ⟨i,o,a,s,hs,ho,pe⟩ := locate b (dbl u) p (by omega)
  obtain ⟨j,r,c,t,ht,hr,qe⟩ := locate b (dbl u) q (by omega)
  have left := (localInfo g hu b hs ho).1
  have right := (localInfo g hu b ht hr).1
  rw [← hs, ← skip, ← pe] at left
  rw [← ht, ← skip, ← qe] at right
  have same := congrArg (List.take 11) matchEq
  simp only [List.take_take, Nat.min_eq_left (by omega : 11 ≤ l)] at same
  have sync := (left (by rw [List.length_drop]; omega)).symm.trans
    ((congrArg (readCode b) same).trans (right (by rw [List.length_drop]; omega)))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj sync
  have il := congrArg List.length hs
  have jl := congrArg List.length ht
  simp only [List.length_drop, List.length_cons] at il jl
  have ij : i < j := by
    apply Classical.byContradiction; intro h
    have ds := (dist b (dbl u) (i:=j) (j:=i) (by omega) (by omega)).1
    omega
  have diff : j ≠ i + u.length := by
    intro hj
    have le : i ≤ u.length := by simp only [dbl, List.length_append] at jl; omega
    have e := one_cycle b u le
    rw [← hj] at e
    omega
  have eq : (enc b ((dbl u).drop i)).take (o+l) =
      (enc b ((dbl u).drop j)).take (o+l) := by
    rw [List.take_add, List.take_add, ← skip, ← skip, ← pe, ← qe, matchEq]
    rw [hs, ht]
    simp only [enc, List.flatMap_cons, List.take_append_of_le_length (Nat.le_of_lt ho)]
  have le : o+l ≤ (enc b ((dbl u).drop j)).length := by
    have e := congrArg List.length (skip b (dbl u) j 0)
    simp only [List.length_drop, Nat.add_zero, Nat.sub_zero] at e
    omega
  obtain ⟨m,hm,he,ml⟩ := pull b _ _ _ le eq
  rw [List.length_drop] at hm
  have gg := g i j m ij (by omega) diff he
  have bound := (dist b (dbl u) (i:=i) (j:=j) (by omega) (by omega)).2
  have slack := (dist b (dbl u) (i:=i+m) (j:=j) (by omega) (by omega)).1
  rw [pos_add] at slack
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega




/-- For denominator k, the shortest forbidden match at distance d
has length d - floor((d-1)/k). An exception of zero exempts no distance. -/
def audit (k exc : Nat) (s : Word) : Bool :=
  (List.range s.length).all fun i =>
    let t := s.drop i
    (List.range (t.length+1)).all fun d =>
      let m := d - (d-1)/k
      decide (d = 0 ∨ d = exc ∨ t.length < d+m ∨ t.take m ≠ (t.drop d).take m)

theorem audited {s : Word} {exc k : Nat} (hk : 0 < k) (h : audit k exc s = true)
    {i j l : Nat} (ij : i < j) (jl : j+l ≤ s.length) (hn : j ≠ i+exc)
    (heq : (s.drop i).take l = (s.drop j).take l) :
    j-i ≤ k * (j-i-l) := by
  let d := j-i
  let m := d - (d-1)/k
  have lt : l < m := by
    apply Classical.byContradiction
    intro hh
    unfold audit at h
    have ok := List.all_eq_true.mp (List.all_eq_true.mp h i
      (List.mem_range.mpr (by omega))) d (List.mem_range.mpr (by rw [List.length_drop]; omega))
    have bad := (of_decide_eq_true ok).resolve_left (by omega)
    have ne := (bad.resolve_left (by omega)).resolve_left (by rw [List.length_drop]; omega)
    apply ne
    rw [List.drop_drop, show i+d = j by omega]
    have eq := congrArg (List.take m) heq
    simpa only [List.take_take, Nat.min_eq_left (by omega : m ≤ l)] using eq
  have hb : (d-1)/k < d-l := by omega
  have hn' := (Nat.div_lt_iff_lt_mul hk).mp hb
  rw [Nat.mul_comm]
  change d ≤ (d-l)*k
  omega

def seedCheck (s : Word) := audit 11 s.length (dbl s)

theorem seedGap (s : Word) (h : seedCheck s = true) : Gap 11 s := by
  intro i j l ij jl hn heq
  exact audited (by decide : 0 < 11) h ij jl hn heq

def Suitable (s : Word) := 2 ≤ s.length ∧ Gap 11 s ∧ ∃ w : Word, s = w ++ [C]

theorem seed (w : Word) (h : seedCheck (w ++ [C]) = true)
    (h₁ : 2 ≤ (w ++ [C]).length) :
    Suitable (w ++ [C]) := ⟨h₁,seedGap _ h,w,rfl⟩

theorem scale (w : Word) : (enc false w).length = 13*w.length := by
  have h := lenBounds false w
  simp only [Bool.false_eq_true, ite_false] at h
  omega

theorem avg (w : Word) : (enc true (enc false w)).length ≤ 20*(enc false w).length := by
  induction w with
  | nil => simp [enc]
  | cons a w ih =>
    have h := cost a
    simp only [enc, List.flatMap_cons, List.flatMap_append, List.length_append, uniform] at *
    omega

theorem grow (w : Word) (h : Suitable w) : Suitable (enc false w) := by
  obtain ⟨h₂,g,t,rfl⟩ := h
  refine ⟨by rw [scale]; omega, liftGap false _ h₂ g, ?_⟩
  refine ⟨enc false t ++ [C,A,B,A,C,B,A,B,C,A,B,A], ?_⟩
  simp only [enc, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  rfl

theorem smallSeeds (n : Nat) (hn : 2 ≤ n) (hm : n < 26) :
    ∃ s, Suitable s ∧ n < s.length ∧ 2*s.length ≤ 3*n := by
  by_cases h3 : n < 3
  · refine ⟨_, seed [A,B] (by decide +kernel) (by decide), ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  by_cases h4 : n < 4
  · refine ⟨_, seed [A,B,A] (by decide +kernel) (by decide), ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  by_cases h6 : n < 6
  · refine ⟨_, seed [A,B,A,C,B] (by decide +kernel) (by decide), ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  by_cases h8 : n < 8
  · refine ⟨_, seed [A,B,A,C,B,A,B] (by decide +kernel) (by decide), ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  by_cases h12 : n < 12
  · refine ⟨_, seed [A,B,A,C,A,B,C,B,A,C,B] (by decide +kernel) (by decide), ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  by_cases h18 : n < 18
  · refine ⟨_, seed [A,B,A,C,A,B,C,A,C,B,A,B,C,B,A,C,B] (by decide +kernel) (by decide), ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have s := grow _ (seed [A] (by decide +kernel) (by decide))
  refine ⟨_,s,?_⟩
  rw [scale]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem seeds (n : Nat) (hn : 2 ≤ n) :
    ∃ s, Suitable s ∧ n < s.length ∧ 2*s.length ≤ 3*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 26
    · exact smallSeeds n hn h
    obtain ⟨s,hs,l,r⟩ := ih (n/13) (by omega) (by omega)
    refine ⟨_,grow _ hs,?_⟩
    rw [scale]
    omega

theorem witnesses (n : Nat) (h : 26 ≤ n) :
    ∃ w : Word, let u := w ++ [C]
                n < u.length ∧ 2*u.length ≤ 3*n ∧
                (enc true u).length ≤ 20*u.length ∧ Gap 27 (enc true u) := by
  obtain ⟨s,hs,l,r⟩ := seeds (n/13) (by omega)
  obtain ⟨le,g,w,hw⟩ := grow _ hs
  refine ⟨w,?_⟩
  dsimp only
  rw [← hw]
  have e := scale s
  exact ⟨by omega, by omega, avg s, liftGap true _ le g⟩



/-- A factor of length p+l, period p, exponent at least α.
The two length-l slices may overlap. There is no least-period condition. -/
def HasPower {X : Type*} (α : ℝ) (x : List X) : Prop :=
  ∃ i p l : ℕ, 0 < p ∧ 0 < l ∧ i+p+l ≤ x.length ∧
    (x.drop i).take l = (x.drop (i+p)).take l ∧ α * p ≤ (p : ℝ) + l

/-- Nonerasing substitutions of letters, extended by concatenation. -/
def NE {D X : Type*} (h : D → List X) : Prop := ∀ d, h d ≠ []

def Matches {D X : Type*} (P : Set (List D)) (x : List X) : Prop :=
  ∃ p ∈ P, ∃ h : D → List X, NE h ∧ ∃ v w, x = v ++ p.flatMap h ++ w

theorem closed {D X : Type*} {P : Set (List D)} {x : List X} (hx : Matches P x)
    {f : X → List X} (hf : NE f) : Matches P (x.flatMap f) := by
  obtain ⟨p,hp,h,hh,v,w,rfl⟩ := hx
  refine ⟨p,hp,fun d => (h d).flatMap f,?_,v.flatMap f,w.flatMap f,?_⟩
  · intro d hnil
    have hn := List.flatMap_eq_nil_iff.mp hnil
    have hne := hh d
    cases he : h d with
    | nil => exact hne he
    | cons a t => exact hf a (hn a (by simp [he]))
  · simp only [List.flatMap_append, List.flatMap_assoc]

theorem power_map {X Y : Type*} (α : ℝ) (x : List X) (f : X → Y)
    (hf : Function.Injective f) : HasPower α (x.map f) ↔ HasPower α x := by
  simp only [HasPower, List.length_map, ← List.map_drop, ← List.map_take,
    hf.list_map.eq_iff]

theorem whole (w : Word) {α : ℝ} (hw : 0 < w.length)
    (h : 1 ≤ ((w ++ [C]).length : ℝ) * (2-α)) :
    HasPower α ((w ++ [C]) ++ w) := by
  refine ⟨0,(w ++ [C]).length,w.length,by simp,hw,by simp; omega,?_,?_⟩
  · rw [Nat.zero_add, List.drop_left, List.drop_zero]
    rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length (by simp)]
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.cast_add,
      Nat.cast_zero, Nat.cast_one] at *
    linarith

theorem prefix_match {X : Type*} {x y : List X} {i l : ℕ} (h : i+l ≤ x.length) :
    ((x ++ y).drop i).take l = (x.drop i).take l := by
  rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- Apart from the full block period we use Gap. For that period
we use the length of the deleted suffix. -/
theorem noPower (v z : Word) (α : ℝ) (ha : 2 - 1/27 < α)
    (g : Gap 27 (v ++ z)) (hl : ((v ++ z).length : ℝ) * (2-α) < z.length) :
    ¬ HasPower α ((v ++ z) ++ v) := by
  rintro ⟨i,p,l,hp,_,he,eq,hex⟩
  by_cases h : p = (v ++ z).length
  · have h₁ : l + z.length ≤ p := by simp only [List.length_append] at *; omega
    have h₂ : (l : ℝ) + z.length ≤ p := by exact_mod_cast h₁
    rw [← h] at hl
    linarith
  · have extend : ((dbl (v ++ z)).drop i).take l =
        ((dbl (v ++ z)).drop (i+p)).take l := by
      unfold dbl
      rw [← List.append_assoc, prefix_match (by omega : i+l ≤ ((v ++ z) ++ v).length),
          prefix_match he]
      exact eq
    have bound := g i (i+p) l (by omega) (by
      simp only [dbl, List.length_append] at *; omega) (by omega) extend
    rw [Nat.add_sub_cancel_left] at bound
    have b : 27*l + p ≤ 27*p := by omega
    have br : 27*(l : ℝ) + p ≤ 27*(p : ℝ) := by exact_mod_cast b
    have pos : 0 < (p : ℝ) := by exact_mod_cast hp
    linarith [mul_lt_mul_of_pos_right ha pos]

theorem ternary (α : ℝ) (ha : 2 - 1/27 < α) (hb : α < 2) :
    ∃ x : Word, HasPower α x ∧ ¬HasPower α (enc true x) := by
  have pos : 0 < 2 - α := by linarith
  let n := ⌊1 / (2-α)⌋₊
  have hn : 26 ≤ n := Nat.le_floor ((le_div_iff₀ pos).mpr (by norm_num; linarith))
  obtain ⟨w,hw⟩ := witnesses n hn
  dsimp only at hw
  obtain ⟨lo,hi,avgB,g⟩ := hw
  have big : 1 / (2-α) < ((w ++ [C]).length : ℝ) :=
    (Nat.floor_lt (by positivity)).mp lo
  have nle : (n : ℝ) * (2-α) ≤ 1 :=
    (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have tiny : ((enc true (w ++ [C])).length : ℝ) * (2-α) < 31 := by
    have b : (enc true (w ++ [C])).length ≤ 30*n := by omega
    have br : ((enc true (w ++ [C])).length : ℝ) ≤ 30*(n : ℝ) := by exact_mod_cast b
    linarith [mul_le_mul_of_nonneg_right br pos.le]
  refine ⟨(w ++ [C]) ++ w,whole _ (by simp only [List.length_append,
    List.length_cons, List.length_nil] at lo; omega) ((div_lt_iff₀ pos).mp big).le,?_⟩
  simp only [enc, List.flatMap_append, List.flatMap_singleton] at g tiny ⊢
  exact noPower _ _ _ ha g (by change _ < ((31 : ℕ) : ℝ); simpa using tiny)

theorem codeNE : NE (code true) := by intro a; cases a <;> decide


/- The short witnesses in this section are from A. Ferudun,
"When Can Patterns Characterise Fractional Powers?", Proposition 6.1.
We need only the certificates through N = 32, verified again below. -/

def Obstruction (α : ℝ) : Prop :=
  ∃ (x : Word) (f : T → Word), NE f ∧ HasPower α x ∧ ¬ HasPower α (x.flatMap f)

theorem shortCert (α : ℝ) (w : Word) (f : T → Word) (k : ℕ)
    (hk : 0 < k) (hw : 0 < w.length) (hf : NE f)
    (test : audit k 0 (((w ++ [C]) ++ w).flatMap f) = true)
    (lo : (k : ℝ) * (2-α) < 1) (hi : 1 ≤ ((w ++ [C]).length : ℝ) * (2-α)) :
    Obstruction α := by
  refine ⟨_, f, hf, whole w hw hi, ?_⟩
  rintro ⟨i,p,l,hp,_,he,eq,hex⟩
  have b := audited hk test (by omega : i < i+p) he (by omega) eq
  rw [Nat.add_sub_cancel_left] at b
  have ll : l ≤ p := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.mul_zero] at b
    omega
  have br : (p : ℝ) ≤ k * ((p : ℝ) - l) := by
    rw [← Nat.cast_sub ll]
    exact_mod_cast b
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp
  linarith [mul_lt_mul_of_pos_right lo pp, mul_le_mul_of_nonneg_left hex kp.le]

def sub1 : T → Word
  | A => [A]
  | B => [B]
  | C => [B,C]
def sub2 : T → Word
  | A => [A]
  | B => [B]
  | C => [C,B,C]
def sub3 : T → Word
  | A => [A]
  | B => [B,C]
  | C => [B,A,C]

theorem initial (α : ℝ) (ha : 4/3 < α) (hb : α ≤ 3/2) : Obstruction α := by
  refine ⟨_, sub1, by intro a; cases a <;> decide,
    whole [A] (by decide) (by norm_num; linarith), ?_⟩
  change ¬ HasPower α [A,B,C,A]
  rintro ⟨i,p,l,hp,hl,he,eq,hex⟩
  change i+p+l ≤ 4 at he
  by_cases h : 3 ≤ p
  · have ep : p = 3 := by omega
    have el : l = 1 := by omega
    subst p l
    norm_num at hex
    linarith
  have q := congrArg List.head? eq
  simp only [List.head?_take, ite_eq_right (by omega : l ≠ 0)] at q
  have pi : p = 1 ∨ p = 2 := by omega
  have ii : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases pi with rfl|rfl <;> rcases ii with rfl|rfl|rfl <;> contradiction

set_option maxHeartbeats 10000000 in
theorem obstruct (α : ℝ) (ha : 4/3 < α) (hb : α < 2) : Obstruction α := by
  by_cases h2 : α ≤ 3/2
  · exact initial α ha h2
  by_cases h4 : α ≤ 2 - 1/4
  · exact shortCert α [A,B,A] sub2 2
      (by decide) (by decide) (by intro a; cases a <;> decide) (by decide +kernel)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h6 : α ≤ 2 - 1/6
  · exact shortCert α [A,C,B,A,B] sub3 4
      (by decide) (by decide) (by intro a; cases a <;> decide) (by decide +kernel)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h8 : α ≤ 2 - 1/8
  · exact shortCert α [B,A,C,A,B,C,A] sub3 6
      (by decide) (by decide) (by intro a; cases a <;> decide) (by decide +kernel)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h12 : α ≤ 2 - 1/12
  · exact shortCert α [B,A,B,C,B,A,C,A,B,C,A] sub3 8
      (by decide) (by decide) (by intro a; cases a <;> decide) (by decide +kernel)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h16 : α ≤ 2 - 1/16
  · exact shortCert α [B,A,C,A,B,C,B,A,B,C,A,C,B,A,B] sub3 12
      (by decide) (by decide) (by intro a; cases a <;> decide) (by decide +kernel)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h24 : α ≤ 2 - 1/24
  · exact shortCert α [B,A,C,A,B,C,A,C,B,A,C,A,B,C,B,A,B,C,A,C,B,A,B] sub3 16
      (by decide) (by decide) (by intro a; cases a <;> decide) (by decide +kernel)
      (by norm_num; linarith) (by norm_num; linarith)
  by_cases h32 : α ≤ 2 - 1/32
  · exact shortCert α [B,A,C,A,B,C,B,A,B,C,A,C,B,A,C,A,B,C,A,C,B,A,B,C,B,A,C,A,B,C,A] sub3 24
      (by decide) (by decide) (by intro a; cases a <;> decide) (by decide +kernel)
      (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨x,hx,hf⟩ := ternary α (by linarith) hb
  exact ⟨x,code true,codeNE,hx,hf⟩


/-- Any alphabet admitting three distinct letters, and any set of patterns
over any variable alphabet, including infinite sets. -/
theorem no_patterns {X D : Type*} (e : T → X) (he : Function.Injective e)
    (α : ℝ) (ha : 4/3 < α) (hb : α < 2) (P : Set (List D)) :
    ¬ ∀ x : List X, HasPower α x ↔ Matches P x := by
  intro equiv
  obtain ⟨x,σ,hσ,hx,hf⟩ := obstruct α ha hb
  let : Nonempty T := ⟨A⟩
  let f : X → List X := fun a => (σ (Function.invFun e a)).map e
  have ne : NE f := by
    intro a
    simpa [f] using hσ (Function.invFun e a)
  have h := closed ((equiv _).mp ((power_map α x e he).mpr hx)) ne
  have eq : (x.map e).flatMap f = (x.flatMap σ).map e := by
    simp only [List.flatMap_map, List.map_flatMap, f,
      show ∀ a, Function.invFun e (e a) = a from Function.leftInverse_invFun he]
  rw [eq] at h
  exact hf ((power_map _ _ _ he).mp ((equiv _).mpr h))

theorem ferudun_window {X D : Type*} (e : T → X) (he : Function.Injective e)
    {α : ℝ} (ha : 2 - 1/65536 < α) (hb : α < 2) (P : Set (List D)) :
    ¬ ∀ x : List X, HasPower α x ↔ Matches P x :=
  no_patterns e he α (by linarith) hb P



/- Completing the classification for every finite alphabet of size at
least three, throughout the interval (1,2). The elementary small-exponent
argument is included so that the proof is independent of prior results. -/
variable {X : Type*}

def twoPatterns : Set Word := {p | p = [A,A] ∨ p = [A,B,A]}

theorem dup_match (x : List X) : ¬ x.Nodup → Matches twoPatterns x := by
  induction x with
  | nil => simp
  | cons a x ih =>
    intro h
    by_cases ha : a ∈ x
    · obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp ha
      by_cases hv : v = []
      · subst v
        exact ⟨[A,A],Or.inl rfl,fun _ => [a],by intro; simp,[],w,rfl⟩
      · let f : T → List X := fun d => if d = B then v else [a]
        exact ⟨[A,B,A],Or.inr rfl,f,by intro d; cases d <;> simp [f,hv],[],w,
          by simp [f]⟩
    · obtain ⟨p,hp,f,hf,v,w,hw⟩ := ih (fun hn => h (List.nodup_cons.mpr ⟨ha,hn⟩))
      exact ⟨p,hp,f,hf,a::v,w,by simp [hw]⟩

theorem match_dup (x : List X) : Matches twoPatterns x → ¬ x.Nodup := by
  rintro ⟨p,hp,f,hf,v,w,rfl⟩ nd
  have hn := (List.nodup_append.mp (List.nodup_append.mp nd).1).2
  have nonempty := hf A
  obtain ⟨a,t,ht⟩ := List.exists_cons_of_ne_nil nonempty
  change p = [A,A] ∨ p = [A,B,A] at hp
  rcases hp with rfl|rfl <;> simp [ht] at hn

theorem first_eq {x : List X} {i j l : ℕ} (hl : 0 < l)
    (h : (x.drop i).take l = (x.drop j).take l) : x[i]? = x[j]? := by
  have e := congrArg List.head? h
  simpa only [List.head?_take, ite_eq_right (by omega : l ≠ 0), List.head?_drop] using e

theorem low_iff [Fintype X] (hs : 0 < Fintype.card X)
    (α : ℝ) (ha : 1 < α) (hb : α ≤ 1 + 1 / (Fintype.card X : ℝ)) (x : List X) :
    HasPower α x ↔ Matches twoPatterns x := by
  constructor
  · rintro ⟨i,p,l,hp,hl,h,eq,_⟩
    apply dup_match
    intro nd
    exact List.nodup_iff_getElem?_ne_getElem?.mp nd i (i+p) (by omega) (by omega)
      (first_eq hl eq)
  · intro hm
    let s := Fintype.card X
    have nd : ¬(x.take (s+1)).Nodup := by
      intro h
      have sub : x.take (s+1) ⊆ (Finset.univ : Finset X).toList := by
        intro a _; simp
      have b : (x.take (s+1)).length ≤ s := by
        simpa [s] using h.length_le_of_subset sub
      rw [List.length_take] at b
      rw [List.take_of_length_le (by omega : x.length ≤ s+1)] at h
      exact match_dup x hm h
    rw [List.nodup_iff_getElem?_ne_getElem?] at nd
    push Not at nd
    obtain ⟨i,j,hij,hj,eq⟩ := nd
    rw [List.length_take] at hj
    simp only [List.getElem?_take, ite_eq_left (by omega : i < s+1),
      ite_eq_left (by omega : j < s+1)] at eq
    refine ⟨i,j-i,1,by omega,by decide,by omega,?_,?_⟩
    · rw [Nat.add_sub_of_le hij.le, List.take_add_one, List.take_add_one]
      simp [eq, List.getElem?_drop]
    · have sp : 0 < (Fintype.card X : ℝ) := by exact_mod_cast hs
      have b : ((j-i : ℕ) : ℝ) ≤ (Fintype.card X : ℝ) := by
        exact_mod_cast (show j-i ≤ s by omega)
      have t := (le_div_iff₀ sp).mp (show α-1 ≤ 1/(Fintype.card X : ℝ) by linarith)
      push_cast
      linarith [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ α-1)]

theorem separated (a : X) (t : List X) (nd : (a :: t).Nodup)
    (α : ℝ) (ha : 1 + 1/((a::t).length : ℝ) < α) :
    ¬ HasPower α ((a :: t) ++ [a]) := by
  rintro ⟨i,p,l,hp,hl,he,eq,hr⟩
  have first := first_eq hl eq
  rw [List.length_append] at he
  change i + p + l ≤ (a::t).length + 1 at he
  rw [List.getElem?_append_left (by omega : i < (a::t).length)] at first
  have last : i+p = (a::t).length := by
    by_contra h
    rw [List.getElem?_append_left (by omega : i+p < (a::t).length)] at first
    exact List.nodup_iff_getElem?_ne_getElem?.mp nd i (i+p) (by omega) (by omega) first
  rw [List.getElem?_append_right last.ge, last, Nat.sub_self] at first
  have z : i = 0 := by
    by_contra h
    exact List.nodup_iff_getElem?_ne_getElem?.mp nd 0 i (by omega) (by omega) first.symm
  have pEq : p = (a::t).length := by omega
  have el : l = 1 := by omega
  rw [pEq, el, Nat.cast_one] at hr
  have pos : 0 < ((a::t).length : ℝ) := by simp; positivity
  have gt := (div_lt_iff₀ pos).mp (show 1/((a::t).length : ℝ) < α-1 by linarith)
  linarith

theorem above {D : Type*} [Fintype X] (hs : 3 ≤ Fintype.card X)
    (α : ℝ) (ha : 1 + 1/(Fintype.card X : ℝ) < α) (hb : α < 2) (P : Set (List D)) :
    ¬ ∀ x : List X, HasPower α x ↔ Matches P x := by
  classical
  obtain ⟨a,b,c,t,hlist⟩ : ∃ a b c t, (Finset.univ : Finset X).toList = a::b::c::t := by
    have he : 3 ≤ (Finset.univ : Finset X).toList.length := by simpa using hs
    generalize (Finset.univ : Finset X).toList = w at *
    match w with
    | [] | [_] | [_,_] => simp at he
    | a::b::c::t => exact ⟨a,b,c,t,rfl⟩
  have nd := (Finset.univ : Finset X).nodup_toList
  rw [hlist] at nd
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd'
  have ab : a ≠ b := nd'.1.1
  have ac : a ≠ c := nd'.1.2.1
  have bc : b ≠ c := nd'.2.1.1
  by_cases h : 4/3 < α
  · let e : T → X := fun d => match d with | A => a | B => b | C => c
    have hi : Function.Injective e := by
      intro x y
      cases x <;> cases y <;> simp [e,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
    exact no_patterns e hi α h hb P
  intro equiv
  have hx : HasPower α [a,b,a] := by
    exact ⟨0,2,1,by decide,by decide,by simp,rfl,by norm_num; linarith⟩
  let f : X → List X := fun z => if z = b then b::c::t else [z]
  have hf : NE f := by intro z; simp [f]; split <;> simp
  have hh := (equiv _).mpr (closed ((equiv _).mp hx) hf)
  have len : (a::b::c::t).length = Fintype.card X := by rw [← hlist]; simp
  apply separated a (b::c::t) nd α (by rw [len]; exact ha)
  simpa [f,ab] using hh

/-- The sharp threshold for arbitrary finite alphabets of size at least 3,
including the endpoint α = 1+1/s. The positive direction uses two patterns. -/
theorem classification (X : Type*) [Fintype X] (hs : 3 ≤ Fintype.card X)
    (α : ℝ) (ha : 1 < α) (hb : α < 2) :
    (∃ P : Set Word, ∀ x : List X, HasPower α x ↔ Matches P x) ↔
      α ≤ 1 + 1 / (Fintype.card X : ℝ) := by
  constructor
  · rintro ⟨P,hP⟩
    exact le_of_not_gt fun h => above hs α h hb P hP
  · intro h
    exact ⟨twoPatterns, low_iff (by omega) α ha h⟩

#print axioms Shallit.ternary
#print axioms Shallit.no_patterns
#print axioms Shallit.ferudun_window
#print axioms Shallit.above
#print axioms Shallit.classification
end Shallit



/- Independent statement audit. Append to the unmodified Shallit.lean.
   The word in the original problem is y^e t, with e positive and t a prefix of y. -/
namespace SourceAudit
open Shallit
variable {X : Type*}

def copies (y : List X) : ℕ → List X
  | 0 => []
  | n+1 => y ++ copies y n

def Original (α : ℝ) (x : List X) : Prop :=
  ∃ (u v y t : List X) (e : ℕ), 0 < e ∧ 0 < y.length ∧ t <+: y ∧
    x = u ++ (copies y e ++ t) ++ v ∧
    y.length < (copies y e ++ t).length ∧
    α ≤ ((copies y e ++ t).length : ℝ) / y.length

theorem pieces (y r : List X) (hy : 0 < y.length) :
    r <+: y ++ r ↔ ∃ k t, t <+: y ∧ r = copies y k ++ t := by
  constructor
  · generalize hlen : r.length = n
    induction n using Nat.strongRecOn generalizing r with
    | ind n ih =>
      intro h
      by_cases less : r.length ≤ y.length
      · have q := List.prefix_iff_eq_take.mp h
        rw [List.take_append_of_le_length less] at q
        exact ⟨0, r, List.prefix_iff_eq_take.mpr q, rfl⟩
      · have hr : r = y ++ r.drop y.length := by
          have w := congrArg (List.take y.length) (List.prefix_iff_eq_take.mp h)
          rw [List.take_take, Nat.min_eq_left (by omega : y.length ≤ r.length), List.take_left] at w
          exact (List.take_append_drop y.length r).symm.trans (by rw [w])
        have hn : r.drop y.length <+: y ++ r.drop y.length := by
          have q := (List.prefix_append_right_inj (l₁ := r.drop y.length) (l₂ := r) y).mp
            (by rw [← hr]; exact h)
          exact q.trans (by rw [← hr])
        obtain ⟨k,t,ht,he⟩ := ih (r.drop y.length).length (by rw [List.length_drop]; omega) _ rfl hn
        exact ⟨k+1,t,ht,hr.trans (by rw [he,copies,List.append_assoc])⟩
  · rintro ⟨k,t,ht,rfl⟩
    induction k with
    | zero =>
      change t <+: y ++ t
      exact ht.trans (List.prefix_append _ _)
    | succ n ih =>
      rw [copies, List.append_assoc]
      exact (List.prefix_append_right_inj y).mpr ih

theorem bridge (α : ℝ) (x : List X) : HasPower α x ↔ Original α x := by
  constructor
  · rintro ⟨i,p,l,hp,hl,he,eq,hr⟩
    let y := (x.drop i).take p
    let r := (x.drop (i+p)).take l
    have ly : y.length = p := by simp only [y,List.length_take,List.length_drop]; omega
    have lr : r.length = l := by simp only [r,List.length_take,List.length_drop]; omega
    have join : y ++ r = (x.drop i).take (p+l) := by rw [List.take_add, List.drop_drop]
    have prefixR : r <+: y ++ r := by
      rw [List.prefix_iff_eq_take, join, lr, List.take_take, Nat.min_eq_left (by omega : l ≤ p+l)]
      exact eq.symm
    obtain ⟨k,t,ht,h⟩ := (pieces y r (by omega)).mp prefixR
    have ey : copies y (k+1) ++ t = y ++ r := by rw [copies,List.append_assoc,← h]
    refine ⟨x.take i, (x.drop i).drop (p+l), y, t, k+1, by omega, by omega, ht, ?_, ?_, ?_⟩
    · rw [ey, join, List.append_assoc, List.take_append_drop, List.take_append_drop]
    · rw [ey, List.length_append]; omega
    · rw [ey, List.length_append, ly, lr, Nat.cast_add]
      exact (le_div_iff₀ (by exact_mod_cast hp : 0 < (p : ℝ))).mpr hr
  · rintro ⟨u,v,y,t,e,he,hy,ht,rfl,hgt,ha⟩
    cases e with
    | zero => omega
    | succ k =>
      let r := copies y k ++ t
      have pr := (pieces y r hy).mpr ⟨k,t,ht,rfl⟩
      have ey : copies y (k+1) ++ t = y ++ r := by rw [copies,List.append_assoc]
      rw [ey, List.length_append] at hgt ha
      rw [ey]
      refine ⟨u.length,y.length,r.length,hy,by omega,by simp only [List.length_append]; omega,?_,?_⟩
      · rw [List.append_assoc, List.drop_left, ← List.drop_drop, List.drop_left,
          List.take_append_of_le_length (by simp : r.length ≤ (y ++ r).length),
          List.append_assoc, List.drop_left, List.take_left]
        exact (List.prefix_iff_eq_take.mp pr).symm
      · rw [Nat.cast_add] at ha
        exact (le_div_iff₀ (by exact_mod_cast hy : 0 < (y.length : ℝ))).mp ha

theorem exact_classification (X : Type*) [Fintype X] (hs : 3 ≤ Fintype.card X)
    (α : ℝ) (ha : 1 < α) (hb : α < 2) :
    (∃ P : Set Word, (∀ p ∈ P, p ≠ []) ∧
      ∀ x : List X, Original α x ↔ Matches P x) ↔
      α ≤ 1 + 1 / (Fintype.card X : ℝ) := by
  constructor
  · rintro ⟨P,_,hh⟩
    exact (classification X hs α ha hb).mp ⟨P, fun x => (bridge _ x).trans (hh x)⟩
  · intro h
    refine ⟨twoPatterns,?_,fun x => (bridge _ _).symm.trans (low_iff (by omega) α ha h x)⟩
    intro p hp
    rcases (show p = [T.A,T.A] ∨ p = [T.A,T.B,T.A] from hp) with rfl|rfl <;> decide

theorem exact_negative {D : Type*} [Fintype X] (hs : 3 ≤ Fintype.card X)
    (α : ℝ) (ha : 1 + 1/(Fintype.card X : ℝ) < α) (hb : α < 2) (P : Set (List D)) :
    ¬ ∀ x : List X, Original α x ↔ Matches P x := by
  intro h
  exact above hs α ha hb P (fun x => (bridge α x).trans (h x))

#print axioms SourceAudit.bridge
#print axioms SourceAudit.exact_classification
#print axioms SourceAudit.exact_negative
end SourceAudit




/- Binary circular words. An off-period match of length l at distance p
must satisfy 3*l ≤ c*p. The two substitution codes use c = 3 and c = 5. -/
namespace Circular
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
abbrev W := List Bool
abbrev Seq := Nat → Bool

def mu (x : Bool) : W := [x,!x]
def sigma : Bool → W
  | false => [false,true]
  | true => [true, false, false, true, false, false, true, true, false, true, true, false]
def block (b x : Bool) := if b then (mu x).flatMap sigma else mu x
def width (b : Bool) := if b then 14 else 2
def rate (b : Bool) := if b then 5 else 3
def keyLen (b : Bool) := if b then 27 else 4
def cut (b : Bool) := if b then 16 else 3

theorem span (b x : Bool) : (block b x).length = width b := by
  cases b <;> cases x <;> rfl

def atB (b x : Bool) (i : Nat) : Bool := ((block b x)[i]?).getD false

theorem marked (b x : Bool) :
    atB b x 0 = x ∧ atB b x (width b - 1) = (if b then x else !x) := by
  cases b <;> cases x <;> decide

def image (b : Bool) (f : Seq) (i : Nat) :=
  atB b (f (i / width b)) (i % width b)

def win (f : Seq) (i n : Nat) := (List.range n).map (fun k => f (i+k))
def Agree (f : Seq) (i p l : Nat) := ∀ j, j < l → f (i+j) = f (i+p+j)
def Good (c N : Nat) (f : Seq) :=
  ∀ i p l : Nat, 0 < p → p < N → Agree f i p l → 3*l ≤ c*p

def dec0 : W → Nat
  | false :: false :: _ => 1
  | false :: true :: false :: false :: _ => 1
  | false :: true :: false :: true :: _ => 0
  | false :: true :: true :: _ => 0
  | true :: false :: false :: _ => 0
  | true :: false :: true :: false :: _ => 0
  | true :: false :: true :: true :: _ => 1
  | true :: true :: _ => 1
  | _ => 0
def dec1 : W → Nat
  | false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 1
  | false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 1
  | false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 3
  | false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 3
  | false :: false :: true :: false :: true :: _ => 11
  | false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 11
  | false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 13
  | false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 4
  | false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 4
  | false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 6
  | false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 6
  | false :: true :: false :: false :: true :: false :: _ => 13
  | false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 2
  | false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 2
  | false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 4
  | false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 4
  | false :: true :: false :: true :: _ => 12
  | false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 12
  | false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: _ => 0
  | false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 0
  | false :: true :: true :: false :: false :: true :: false :: true :: _ => 8
  | false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 8
  | false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 10
  | false :: true :: true :: false :: true :: false :: _ => 10
  | false :: true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 5
  | false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 5
  | false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 7
  | false :: true :: true :: false :: true :: true :: false :: true :: _ => 7
  | true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 0
  | true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 0
  | true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 2
  | true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 2
  | true :: false :: false :: true :: false :: true :: _ => 10
  | true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 10
  | true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 12
  | true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 3
  | true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 3
  | true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 5
  | true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 5
  | true :: false :: true :: false :: _ => 12
  | true :: false :: true :: true :: false :: false :: true :: false :: false :: _ => 13
  | true :: false :: true :: true :: false :: false :: true :: false :: true :: _ => 7
  | true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 7
  | true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 9
  | true :: false :: true :: true :: false :: true :: _ => 9
  | true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 13
  | true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: true :: true :: _ => 1
  | true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 1
  | true :: true :: false :: false :: true :: false :: true :: _ => 9
  | true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 9
  | true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 11
  | true :: true :: false :: true :: false :: _ => 11
  | true :: true :: false :: true :: true :: false :: false :: true :: false :: _ => 6
  | true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: false :: _ => 6
  | true :: true :: false :: true :: true :: false :: false :: true :: true :: false :: false :: true :: false :: false :: true :: true :: false :: true :: true :: false :: true :: _ => 8
  | true :: true :: false :: true :: true :: false :: true :: _ => 8
  | _ => 0
def phase (b : Bool) := if b then dec1 else dec0

def four (a c d e : Bool) : Seq
  | 0 => a
  | 1 => c
  | 2 => d
  | _ => e

def localTest (b a c d e : Bool) : Bool :=
  let y := image b (four a c d e)
  (List.range (width b)).all fun r =>
    decide (phase b (win y r (keyLen b)) = r) &&
    (List.range (cut b)).all fun p =>
      let t := rate b * p / 3 + 1
      decide (p % width b = 0 ∨ win y r t ≠ win y (r+p) t)

set_option maxHeartbeats 20000000 in
theorem local_ok (b a c d e : Bool) (h : ¬(a = c ∧ c = d)) (k : ¬(c = d ∧ d = e)) :
    localTest b a c d e = true := by
  cases a <;> cases c <;> cases d <;> cases e <;> cases b <;>
    first | exact False.elim (h ⟨rfl,rfl⟩) | exact False.elim (k ⟨rfl,rfl⟩) | decide +kernel


theorem eqWin {f : Seq} {i p l : Nat} (h : Agree f i p l) (m : Nat) (hm : m ≤ l) :
    win f i m = win f (i+p) m := by
  apply List.map_inj_left.mpr
  intro j hj
  exact h _ (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hm)

theorem triple {f : Seq} {N : Nat} (hn : 2 ≤ N) (g : Good 3 N f) (i : Nat) :
    ¬(f i = f (i+1) ∧ f (i+1) = f (i+2)) := by
  intro eq
  have a : Agree f i 1 2 := by
    intro j hj
    rcases (by omega : j=0 ∨ j=1) with rfl | rfl
    · exact eq.1
    · exact eq.2
  have := g i 1 2 (by decide) (by omega) a
  omega

theorem four_eq (f : Seq) (n j : Nat) (lt : j < 4) :
    f (n+j) = four (f n) (f (n+1)) (f (n+2)) (f (n+3)) j := by
  rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3) with h|h|h|h <;> rw [h] <;> rfl

theorem context (b : Bool) (f : Seq) (i v m : Nat)
    (h : v+m ≤ 3*width b) :
    let n := i / width b
    let r := i % width b
    let y := image b (four (f n) (f (n+1)) (f (n+2)) (f (n+3)))
    win (image b f) (i+v) m = win y (r+v) m := by
  intro n r y
  apply List.map_inj_left.mpr
  intro k hk
  have kl := List.mem_range.mp hk
  let j := (r+v+k) / width b
  have a : (i+v+k) / width b = n+j ∧
      (i+v+k) % width b = (r+v+k) % width b ∧ j < 4 := by
    unfold j r n
    cases b <;> simp only [width, Bool.false_eq_true, ite_false, ite_true] at * <;> omega
  unfold y image
  rw [a.1, a.2.1]
  change atB b (f (n+j)) _ = atB b (four _ _ _ _ j) _
  rw [four_eq f n j a.2.2]

theorem info (b : Bool) {f : Seq} {N : Nat} (hn : 2 ≤ N) (g : Good 3 N f) (i : Nat) :
    phase b (win (image b f) i (keyLen b)) = i % width b ∧
    ∀ p, p < cut b → p % width b ≠ 0 →
      let t := rate b * p / 3 + 1
      win (image b f) i t ≠ win (image b f) (i+p) t := by
  let n := i / width b
  have ok := local_ok b _ _ _ _ (triple hn g n) (triple hn g (n+1))
  have pos : 0 < width b := by cases b <;> decide
  unfold localTest at ok
  have hh := List.all_eq_true.mp ok (i % width b) (List.mem_range.mpr (Nat.mod_lt _ pos))
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hh
  constructor
  · have eq := context b f i 0 (keyLen b) (by cases b <;> decide)
    simp only [Nat.add_zero] at eq
    rw [eq]
    exact hh.1
  · intro p hp he t
    have le : p+t ≤ 3*width b := by
      unfold t
      cases b <;> simp only [width,cut,rate,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
    have eq := context b f i 0 t (by omega)
    simp only [Nat.add_zero] at eq
    rw [eq, context b f i p t le]
    exact (hh.2 p hp).resolve_left he

theorem aligned (b : Bool) {f : Seq} {N : Nat} (hn : 2 ≤ N) (g : Good 3 N f)
    {i p l : Nat} (h : Agree (image b f) i p l) (bad : rate b * p < 3*l) :
    p % width b = 0 := by
  by_cases hc : p < cut b
  · apply Classical.byContradiction
    intro ne
    exact (info b hn g i).2 p hc ne (eqWin h _ (by omega))
  have le : keyLen b ≤ l := by
    cases b <;> simp only [keyLen,rate,cut,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  have eq := (info b hn g i).1.symm.trans
    ((congrArg (phase b) (eqWin h _ le)).trans (info b hn g (i+p)).1)
  cases b <;> simp only [width,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem liftGood (b : Bool) {f : Seq} {N : Nat} (hn : 2 ≤ N) (g : Good 3 N f) :
    Good (rate b) (width b * N) (image b f) := by
  intro i p l hp pn h
  apply Classical.byContradiction
  intro bad
  have al := aligned b hn g h (Nat.lt_of_not_le bad)
  let d := p / width b
  let a := i / width b
  let m := (i % width b + l - 1) / width b + 1
  have bounds : 0 < d ∧ d < N ∧ width b ≤ l ∧ d < m := by
    unfold d m
    cases b <;> simp only [rate,width,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  have ag : Agree f a d m := by
    intro j hj
    let k := if j = 0 then width b - 1 - i % width b else j*width b - i % width b
    have ar : k < l ∧ (i+k) / width b = a+j ∧ (i+p+k) / width b = a+d+j ∧
        (i+p+k) % width b = (i+k) % width b ∧
        ((i+k) % width b = 0 ∨ (i+k) % width b = width b - 1) := by
      unfold m at hj
      unfold k a d
      cases b <;> simp only [width,Bool.false_eq_true,ite_false,ite_true] at * <;>
        split <;> omega
    have e := h k ar.1
    simp only [image, ar.2.1, ar.2.2.1, ar.2.2.2.1] at e
    rcases ar.2.2.2.2 with he|he
    · simpa only [he,(marked b _).1] using e
    · rw [he, (marked b _).2, (marked b _).2] at e
      cases b <;> simpa using e
  have := g a d m bounds.1 bounds.2.1 ag
  omega




open SourceAudit
theorem copies_len {X : Type _} (w : List X) (m : ℕ) : (copies w m).length = m*w.length := by
  induction m with
  | zero => simp [copies]
  | succ m ih => simp only [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_flat {X Y : Type _} (w : List X) (f : X → List Y) (m : ℕ) :
    (copies w m).flatMap f = copies (w.flatMap f) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies, List.flatMap_append, ih, copies]

theorem copies_end {X : Type _} (w : List X) (m : ℕ) :
    copies w (m+1) = copies w m ++ w := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    calc
      copies w (m+2) = w ++ copies w (m+1) := rfl
      _ = w ++ (copies w m ++ w) := by rw [ih]
      _ = _ := by rw [← List.append_assoc]; rfl

def Reads (w : W) (f : Seq) :=
  ∀ m i, i < (copies w m).length → (copies w m)[i]? = some (f i)
def Clean (c : ℕ) (w : W) := ∃ f, Good c w.length f ∧ Reads w f

def cycle (w : W) (i : ℕ) : Bool := (w[i % w.length]?).getD false

theorem cycleReads (w : W) : Reads w (cycle w) := by
  intro m
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    intro i hi
    rw [copies,List.length_append] at hi
    rw [copies]
    by_cases h : i < w.length
    · rw [List.getElem?_append_left h]
      simp [cycle,Nat.mod_eq_of_lt h,List.getElem?_eq_getElem h]
    · rw [List.getElem?_append_right (by omega), ih _ (by omega)]
      have hh : (i-w.length) % w.length = i % w.length := by
        calc
          _ = ((i-w.length)+w.length) % w.length := (Nat.add_mod_right _ _).symm
          _ = _ := by rw [Nat.sub_add_cancel (by omega)]
      simp only [cycle, hh]

def basicTest (w : W) :=
  (List.range w.length).all fun i => (List.range w.length).all fun p =>
    decide (p = 0 ∨ win (cycle w) i (p+1) ≠ win (cycle w) (i+p) (p+1))

theorem fromTest (w : W) (h : basicTest w = true) : Clean 3 w := by
  refine ⟨cycle w, ?_, cycleReads w⟩
  intro i p l hp hn ag
  apply Classical.byContradiction
  intro bad
  have eq := eqWin ag (p+1) (by omega)
  have red (v : Nat) : win (cycle w) (i+v) (p+1) =
      win (cycle w) (i%w.length+v) (p+1) := by
    apply List.map_inj_left.mpr
    intro k _
    simp only [cycle, Nat.add_assoc,Nat.mod_add_mod]
  have aux := red 0
  simp only [Nat.add_zero] at aux
  rw [aux, red] at eq
  unfold basicTest at h
  have q := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr
    (Nat.mod_lt i (by omega)))) p (List.mem_range.mpr hn)
  exact ((of_decide_eq_true q).resolve_left (by omega)) eq

theorem encLen (b : Bool) (w : W) : (w.flatMap (block b)).length = width b * w.length := by
  induction w with
  | nil => simp
  | cons x w ih => simp only [List.flatMap_cons,List.length_append,span,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem encAt (b : Bool) (w : W) (i : ℕ) (h : i < width b * w.length)
    (x : Bool) (hx : w[i / width b]? = some x) :
    (w.flatMap (block b))[i]? = some (atB b x (i % width b)) := by
  induction w generalizing i with
  | nil => simp at h
  | cons c w ih =>
    rw [List.flatMap_cons]
    by_cases hi : i < width b
    · rw [Nat.div_eq_of_lt hi] at hx
      have e : c = x := by simpa using hx
      subst c
      have ht : i < (block b x).length := by rw [span]; exact hi
      rw [List.getElem?_append_left ht]
      simp [atB,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem ht]
    · rw [List.getElem?_append_right (by rw [span]; omega), span]
      have a : i / width b = (i-width b) / width b + 1 ∧
          i % width b = (i-width b) % width b := by
        cases b <;> simp only [width,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
      rw [a.1,List.getElem?_cons_succ] at hx
      rw [a.2]
      rw [List.length_cons, Nat.mul_succ] at h
      exact ih _ (by omega) hx

theorem liftClean (b : Bool) (w : W) (hw : 2 ≤ w.length) (hc : Clean 3 w) :
    Clean (rate b) (w.flatMap (block b)) := by
  obtain ⟨f,g,r⟩ := hc
  refine ⟨image b f, by rw [encLen]; exact liftGood b hw g, ?_⟩
  intro m i hi
  rw [← copies_flat] at hi ⊢
  rw [encLen] at hi
  apply encAt b _ i hi
  apply r
  cases b <;> simp only [width,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem muLen (w : W) : (w.flatMap mu).length = 2*w.length := encLen false w
theorem sigmaLen (w : W) :
    ((w.flatMap mu).flatMap sigma).length = 14*w.length := by
  rw [List.flatMap_assoc]
  exact encLen true w

theorem muGood (w : W) (h : 2 ≤ w.length) (g : Clean 3 w) :
    Clean 3 (w.flatMap mu) := liftClean false w h g

theorem sigmaGood (w : W) (h : 2 ≤ w.length) (g : Clean 3 w) :
    Clean 5 ((w.flatMap mu).flatMap sigma) := by
  rw [List.flatMap_assoc]
  exact liftClean true w h g



theorem longBlock (n : ℕ) :
    ∃ v : W, n+2 ≤ (false::v).length ∧ Clean 3 (false::v) := by
  induction n with
  | zero => exact ⟨[true], by decide, fromTest _ (by decide +kernel)⟩
  | succ n ih =>
    obtain ⟨v,h,g⟩ := ih
    have e := muLen (false::v)
    exact ⟨true :: v.flatMap mu, by
      change n+1+2 ≤ ((false::v).flatMap mu).length
      omega, muGood (false::v) (by omega) g⟩

theorem dense (n : ℕ) (hn : 3 ≤ n) (a : Bool) :
    ∃ v : W, let w := v ++ [a]
             2 ≤ w.length ∧ n < 2*w.length ∧ 4*w.length ≤ 3*n ∧ Clean 3 w := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases h : n = 3
    · subst n
      cases a
      · exact ⟨[true], by decide, by decide, by decide, fromTest _ (by decide +kernel)⟩
      · exact ⟨[false], by decide, by decide, by decide, fromTest _ (by decide +kernel)⟩
    by_cases h' : n < 6
    · cases a
      · refine ⟨[false,true], by decide, ?_, ?_, fromTest _ (by decide +kernel)⟩ <;>
          simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
      · refine ⟨[false,false], by decide, ?_, ?_, fromTest _ (by decide +kernel)⟩ <;>
          simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
    obtain ⟨v,hv⟩ := ih (n/2) (by omega) (by omega) (!a)
    dsimp only at hv
    obtain ⟨h₂,lo,hi,g⟩ := hv
    have eq : (v ++ [!a]).flatMap mu = (v.flatMap mu ++ [!a]) ++ [a] := by
      simp [mu,List.append_assoc]
    refine ⟨v.flatMap mu ++ [!a], ?_⟩
    dsimp only
    rw [← eq, muLen]
    exact ⟨by omega,by omega,by omega,muGood _ h₂ g⟩

def mid : Bool → W
  | false => [false]
  | true => [true,false,true,true,false,true]

theorem midGood : Clean 3 ([false,false,true].flatMap mid) :=
  fromTest _ (by decide +kernel)


open Shallit

/-- A long enough periodic prefix has the required power. -/
theorem yesRep {α : ℝ} (k : ℕ) (hk : 2 ≤ k) (v : W)
    (h : 1 ≤ ((k : ℝ)+1-α) * ((v ++ [true]).length : ℝ)) :
    HasPower α (copies (v ++ [true]) k ++ v) := by
  let u := v ++ [true]
  have pos : 0 < u.length := by simp [u]
  have big : u.length < (copies u k ++ v).length := by
    rw [List.length_append (as := copies u k),copies_len]
    have := Nat.mul_le_mul_right u.length hk
    omega
  apply (SourceAudit.bridge _ _).mpr
  refine ⟨[],[],u,v,k,by omega,pos,List.prefix_append _ _,by simp [u],big,?_⟩
  apply (le_div_iff₀ (by exact_mod_cast pos : 0 < (u.length : ℝ))).mpr
  have e : (u.length : ℝ) = (v.length : ℝ) + 1 := by simp [u]
  rw [List.length_append (as := copies u k), copies_len,Nat.cast_add,Nat.cast_mul]
  change 1 ≤ ((k : ℝ)+1-α) * (u.length : ℝ) at h
  linarith

/-- Passing from a periodic sequence to a truncated finite repetition. -/
theorem noRep {α : ℝ} {c : ℕ} (k : ℕ) (v z : W)
    (g : Clean c (v ++ z)) (hc : (c : ℝ) < 3*(α-1)) (ha : 0 < α)
    (h : ((k : ℝ)+1-α) * ((v ++ z).length : ℝ) < z.length) :
    ¬ HasPower α (copies (v ++ z) k ++ v) := by
  let u := v ++ z
  let x := copies u k ++ v
  have e : x ++ z = copies u (k+1) := by rw [copies_end]; simp only [x,List.append_assoc]; rfl
  have lim : (x.length : ℝ) < α * u.length := by
    have a : (u.length : ℝ) = v.length + (z.length : ℝ) := by simp [u]
    change ((k : ℝ)+1-α) * (u.length : ℝ) < z.length at h
    unfold x
    rw [List.length_append,copies_len,Nat.cast_add,Nat.cast_mul]
    linarith
  change ¬HasPower α x
  rintro ⟨i,p,l,hp,hl,he,eq,hr⟩
  have pn : p < u.length := by
    by_contra! bad
    have q : (u.length : ℝ) ≤ p := by exact_mod_cast bad
    have q' : (p : ℝ) + l ≤ x.length := by exact_mod_cast (show p+l ≤ x.length by omega)
    linarith [mul_le_mul_of_nonneg_left q ha.le]
  obtain ⟨f,gf,r⟩ := g
  have read (a : ℕ) (le : a < x.length) : x[a]? = some (f a) := by
    rw [← List.getElem?_append_left (l₂ := z) le, e]
    apply r
    rw [← e,List.length_append]
    omega
  have ag : Agree f i p l := by
    intro j hj
    have eq' := congrArg (fun s : W => s[j]?) eq
    simp only [List.getElem?_take,ite_eq_left hj,List.getElem?_drop] at eq'
    rw [read _ (by omega),read _ (by omega)] at eq'
    exact Option.some.inj eq'
  have b : 3*(l : ℝ) ≤ (c : ℝ)*p := by exact_mod_cast gf i p l hp pn ag
  have pos : (0:ℝ) < p := by exact_mod_cast hp
  linarith [mul_lt_mul_of_pos_right hc pos]

def Stops (α : ℝ) := ∃ (x : W) (f : Bool → W), NE f ∧ HasPower α x ∧ ¬HasPower α (x.flatMap f)

theorem build {α : ℝ} (k : ℕ) (hk : 2 ≤ k) (v : W) (f : Bool → W) (nf : NE f)
    (c : ℕ) (clean : Clean c ((v ++ [true]).flatMap f)) (hc : (c:ℝ) < 3*(α-1))
    (lo : 1 ≤ ((k:ℝ)+1-α) * ((v ++ [true]).length : ℝ))
    (hi : ((k:ℝ)+1-α) * (((v ++ [true]).flatMap f).length : ℝ) < (f true).length) :
    Stops α := by
  refine ⟨_,f,nf,yesRep k hk v lo,?_⟩
  have ha : 0 < α := by linarith [Nat.cast_nonneg (α:=ℝ) c]
  rw [List.flatMap_append,copies_flat]
  simp only [List.flatMap_append,List.flatMap_singleton] at clean hi ⊢
  exact noRep k (v.flatMap f) (f true) clean hc ha hi

theorem lower (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (a : (k:ℝ) < α) (b : α ≤ k + (1:ℝ)/2) :
    Stops α := by
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < α - k := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (α-k))
  obtain ⟨v,hv,g⟩ := longBlock n
  let f : Bool → W := fun b => if b then v else [false]
  have nf : NE f := by
    intro x
    have nv : v ≠ [] := by intro h; rw [h] at hv; simp at hv
    cases x <;> simp [f,nv]
  have yy : ([false] ++ [true]).flatMap f = false :: v := by simp [f]
  refine build k hk [false] f nf 3 (by rw [yy]; exact g)
    (by norm_num; linarith) (by norm_num; linarith) ?_
  have nb : (n:ℝ) < (false::v).length := by exact_mod_cast (show n < (false::v).length by omega)
  have q := (div_lt_iff₀ hp).mp (hn.trans nb)
  rw [yy]
  change _ < (v.length : ℝ)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at q ⊢
  linarith

theorem middle (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (a : (k:ℝ)+1/2 < α)
    (b : α ≤ k + (2:ℝ)/3) : Stops α := by
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine build k hk [false,false] mid (by intro x; cases x <;> decide) 3 midGood
    (by norm_num; linarith) (by norm_num; linarith) ?_
  change ((k:ℝ)+1-α) * ((8:ℕ):ℝ) < ((6:ℕ):ℝ)
  norm_num
  linarith

theorem upper (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (a : (k:ℝ)+2/3 < α)
    (b : α < k + (1:ℝ)) : Stops α := by
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  let δ : ℝ := k + 1 - α
  have pos : 0 < δ := by unfold δ; linarith
  let n := ⌊1/δ⌋₊
  have n3 : 3 ≤ n := Nat.le_floor ((le_div_iff₀ pos).mpr (by unfold δ; norm_num; linarith))
  obtain ⟨v,h⟩ := dense n n3 false
  let w := v ++ [false]
  change 2 ≤ w.length ∧ n < 2*w.length ∧ 4*w.length ≤ 3*n ∧ Clean 3 w at h
  obtain ⟨h₂,lo,hi,g⟩ := h
  let u := v.flatMap mu ++ [false]
  have splitW : u ++ [true] = w.flatMap mu := by
    simp [w,u,mu,List.append_assoc]
  have lo' : 1 / δ < ((w.flatMap mu).length : ℝ) :=
    (Nat.floor_lt (by positivity)).mp (by rw [muLen]; exact lo)
  have hi' : (n:ℝ)*δ ≤ 1 := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  refine build k hk u sigma (by intro x; cases x <;> decide) 5
    (by rw [splitW]; exact sigmaGood w h₂ g) (by norm_num; linarith) ?_ ?_
  · rw [splitW, mul_comm]
    exact ((div_lt_iff₀ pos).mp lo').le
  · rw [splitW,sigmaLen]
    change δ * ((14*w.length:ℕ):ℝ) < ((12:ℕ):ℝ)
    have bd : ((14*w.length:ℕ):ℝ) ≤ 11*(n:ℝ) := by
      exact_mod_cast (show 14*w.length ≤ 11*n by omega)
    have r := mul_le_mul_of_nonneg_left bd pos.le
    norm_num only [Nat.cast_ofNat]
    linarith

theorem binary (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (ha : (k:ℝ) < α) (hb : α < (k:ℝ)+1) :
    Stops α := by
  by_cases h : α ≤ (k:ℝ)+1/2
  · exact lower k hk α ha h
  by_cases h' : α ≤ (k:ℝ)+2/3
  · exact middle k hk α (lt_of_not_ge h) h'
  exact upper k hk α (lt_of_not_ge h') hb

#print axioms Circular.binary




/-- Negative witnesses work over every larger alphabet. -/
theorem extend {X D : Type*} (e : Bool → X) (he : Function.Injective e)
    {α : ℝ} (s : Stops α) (P : Set (List D)) :
    ¬ ∀ x : List X, Original α x ↔ Matches P x := by
  intro h
  obtain ⟨u,f,nf,h₁,h₂⟩ := s
  let m : X → List X := fun x => (f (Function.invFun e x)).map e
  have nm : NE m := by
    intro a
    simpa [m] using nf (Function.invFun e a)
  have cert := (power_map α u e he).mpr h₁
  have ma := (h _).mp ((bridge _ _).mp cert)
  have mb := closed ma nm
  have eq : (u.map e).flatMap m = (u.flatMap f).map e := by
    simp only [List.flatMap_map,List.map_flatMap,m,
      show ∀ a, Function.invFun e (e a) = a from Function.leftInverse_invFun he]
  rw [eq] at mb
  exact h₂ ((power_map _ _ _ he).mp ((bridge _ _).mpr ((h _).mpr mb)))

def Nonintegral (α : ℝ) := ∀ z : ℤ, α ≠ (z : ℝ)

theorem high {X D : Type*} [Fintype X] (hs : 2 ≤ Fintype.card X)
    (α : ℝ) (h : 2 < α) (ni : Nonintegral α) (P : Set (List D)) :
    ¬ ∀ x : List X, Original α x ↔ Matches P x := by
  let k := ⌊α⌋₊
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; linarith)
  have lo : (k:ℝ) < α := by
    have hn : α ≠ (k:ℝ) := by simpa using ni (k:ℤ)
    exact lt_of_le_of_ne (Nat.floor_le (by linarith)) (Ne.symm hn)
  have bad := binary k hk α lo (Nat.lt_floor_add_one _)
  obtain ⟨a,b,t,he⟩ : ∃ a b t, (Finset.univ : Finset X).toList = a::b::t := by
    have le : 2 ≤ (Finset.univ : Finset X).toList.length := by simpa using hs
    generalize (Finset.univ : Finset X).toList = w at *
    match w with
    | [] | [_] => simp at le
    | a::b::t => exact ⟨a,b,t,rfl⟩
  have nd := (Finset.univ : Finset X).nodup_toList
  rw [he] at nd
  have ab : a ≠ b := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (by simp [eq])
  let e : Bool → X := fun x => if x then a else b
  have inj : Function.Injective e := by
    intro x y
    cases x <;> cases y <;> simp [e,ab,Ne.symm ab]
  exact extend e inj bad P

theorem different (α : ℝ) (ni : Nonintegral α) : α ≠ 2 := by simpa using ni 2

/-- One set of patterns cannot work simultaneously over all finite
alphabets. The counterexample alphabet can be chosen to have size ≥ 3. -/
theorem universal {D : Type*} (α : ℝ) (ha : 1 < α) (ni : Nonintegral α)
    (P : Set (List D)) :
    ∃ s : ℕ, 3 ≤ s ∧ ¬ ∀ x : List (Fin s), Original α x ↔ Matches P x := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (α-1))
  let s := m+3
  have big : 3 ≤ Fintype.card (Fin s) := by rw [Fintype.card_fin]; unfold s; omega
  refine ⟨s,by unfold s; omega,?_⟩
  rcases lt_or_gt_of_ne (different α ni) with lt | gt
  · have r : (1:ℝ) / (α-1) < (s:ℝ) :=
      lt_trans hm (by exact_mod_cast (show m < s by unfold s; omega))
    have b := (div_lt_iff₀ (by linarith : 0 < α-1)).mp r
    apply exact_negative big α _ lt P
    rw [Fintype.card_fin]
    have sp : 0 < (s:ℝ) := by unfold s; positivity
    have le := (div_lt_iff₀ sp).mpr (by linarith : (1:ℝ) < (α-1)*s)
    linarith
  · exact high (by omega) α gt ni P


/-- Finite lists give explicit finite pattern sets. -/
def FiniteSolution (X : Type*) (α : ℝ) :=
  ∃ ps : List Word, (∀ p ∈ ps, p ≠ []) ∧
    ∀ x : List X, Original α x ↔ Matches {p | p ∈ ps} x

theorem small {X : Type*} [Fintype X] (hs : 0 < Fintype.card X)
    (α : ℝ) (ha : 1 < α) (hb : α ≤ 1 + 1/(Fintype.card X : ℝ)) :
    FiniteSolution X α := by
  refine ⟨[[T.A,T.A],[T.A,T.B,T.A]], by simp, fun x => ?_⟩
  have e : {p : Word | p ∈ [[T.A,T.A],[T.A,T.B,T.A]]} = twoPatterns := by
    ext p
    simp [twoPatterns]
  rw [e,← bridge,low_iff hs α ha hb]

theorem mapRepeated {X : Type*} (n : ℕ) (h : T → List X) :
    (List.replicate n T.A).flatMap h = copies (h T.A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatMap_cons,ih,copies]

theorem unary {X : Type*} [Fintype X] (hs : Fintype.card X = 1)
    (α : ℝ) (ha : 1 < α) : FiniteSolution X α := by
  have unique (u v : X) : u = v := by
    by_contra h
    have nd : [u,v].Nodup := by simp [h]
    have sub : [u,v] ⊆ (Finset.univ : Finset X).toList := by intro i _; simp
    have t := nd.length_le_of_subset sub
    simp [hs] at t
  have same (v w : List X) (l : v.length = w.length) : v = w :=
    List.ext_get l (fun _ _ _ => unique _ _)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let n := ⌈α⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by linarith)
  refine ⟨[List.replicate n T.A],?_,fun x => ?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact List.length_pos_iff.mp (by simpa using hn)
  have hp : HasPower α x ↔ n ≤ x.length := by
    constructor
    · rintro ⟨i,p,l,pp,_,le,_,e⟩
      have p1 : (1:ℝ) ≤ p := by exact_mod_cast pp
      have b : (p:ℝ) + l ≤ x.length := by exact_mod_cast (show p+l ≤ x.length by omega)
      exact Nat.ceil_le.mpr (by linarith [mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ α)])
    · intro h
      have b : α ≤ (x.length:ℝ) := Nat.ceil_le.mp h
      have l : 1 < x.length := by exact_mod_cast (ha.trans_le b)
      refine ⟨0,1,x.length-1,by omega,by omega,by omega,same _ _ ?_,?_⟩
      · simp only [List.length_take,List.length_drop]; omega
      · rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith
  rw [← bridge,hp]
  constructor
  · intro h
    let f : T → List X := fun _ => [a]
    refine ⟨List.replicate n T.A, List.mem_singleton_self _, f, by intro d; simp [f],
      [],x.drop n,?_⟩
    have e : x.take n = copies (f T.A) n := same _ _ (by simp [copies_len,f,h])
    rw [List.nil_append,mapRepeated,← e,List.take_append_drop]
  · rintro ⟨p,pm,f,nf,v,w,rfl⟩
    obtain rfl := List.mem_singleton.mp pm
    have h : 1 ≤ (f T.A).length := List.length_pos_iff.mpr (nf _)
    have m := Nat.mul_le_mul_left n h
    rw [List.length_append,List.length_append,mapRepeated,copies_len]
    omega

def squares : Set Word := {p | p = [T.A,T.A]}

theorem sq {X : Type*} (u y v : List X) (hy : y ≠ []) :
    Matches squares (u ++ (y ++ y) ++ v) := by
  exact ⟨[T.A,T.A], rfl, fun _ => y, fun _ => hy, u,v,by simp⟩

theorem fourLetters {X : Type*} [Fintype X] (hs : Fintype.card X = 2)
    (x : List X) (hx : 4 ≤ x.length) : Matches squares x := by
  have alt (a b c : X) (ab : a ≠ b) (bc : b ≠ c) : a = c := by
    by_contra ac
    have nd : [a,b,c].Nodup := by simp [ab,bc,ac]
    have sub : [a,b,c] ⊆ (Finset.univ : Finset X).toList := by intro i _; simp
    have t := nd.length_le_of_subset sub
    simp [hs] at t
  match x with
  | [] | [_] | [_,_] | [_,_,_] => simp at hx
  | a::b::c::d::t =>
    by_cases ab : a = b
    · subst b; exact sq [] [a] (c::d::t) (by simp)
    by_cases bc : b = c
    · subst c; exact sq [a] [b] (d::t) (by simp)
    by_cases cd : c = d
    · subst d; exact sq [a,b] [c] t (by simp)
    have ac := alt a b c ab bc
    have bd := alt b c d bc cd
    subst c d
    exact sq [] [a,b] t (by simp)

theorem two {X : Type*} [Fintype X] (hs : Fintype.card X = 2)
    (α : ℝ) (ha : 1 < α) (hb : α < 2) : FiniteSolution X α := by
  by_cases lo : α ≤ 1 + 1/(Fintype.card X:ℝ)
  · exact small (by omega) α ha lo
  have h3 : 3/2 < α := by rw [hs] at lo; norm_num at lo; linarith
  refine ⟨[[T.A,T.A]],by simp,fun x => ?_⟩
  have e : {p : Word | p ∈ [[T.A,T.A]]} = squares := by ext p; simp [squares]
  rw [e]
  constructor
  · intro h
    by_cases big : 4 ≤ x.length
    · exact fourLetters hs x big
    obtain ⟨i,p,l,hp,hl,le,eq,hr⟩ := (bridge _ _).mpr h
    have pe : p = 1 := by
      by_contra bad
      have b : (p:ℝ) + l ≤ 3 := by exact_mod_cast (show p+l ≤ 3 by omega)
      have p2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
      linarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ α)]
    subst p
    have h₁ : i < x.length := by omega
    have h₂ : i+1 < x.length := by omega
    have a := first_eq hl eq
    rw [List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂] at a
    have b := Option.some.inj a
    have t := List.take_append_drop i x
    rw [List.drop_eq_getElem_cons h₁,List.drop_eq_getElem_cons h₂, ← b] at t
    exact t ▸ (show Matches squares (x.take i ++ x[i]::x[i]::x.drop (i+2)) from
      by simpa using sq (x.take i) [x[i]] (x.drop (i+2)) (by simp))
  · rintro ⟨p,pm,f,nf,v,w,rfl⟩
    change p = [T.A,T.A] at pm
    subst p
    have hy := List.length_pos_iff.mpr (nf T.A)
    have pos : (0:ℝ) < (f T.A).length := by exact_mod_cast hy
    refine ⟨v,w,f T.A,[],2,by decide,hy,by simp,by simp [copies],?_,?_⟩
    · simp [copies]; omega
    · apply (le_div_iff₀ pos).mpr
      simp [copies]
      linarith [mul_lt_mul_of_pos_right hb pos]



def Allowed (s : ℕ) (α : ℝ) :=
  s = 1 ∨ (s = 2 ∧ α < 2) ∨ (3 ≤ s ∧ α ≤ 1 + 1 / (s:ℝ))

/-- Negative direction for arbitrary pattern sets over any variable alphabet. -/
theorem fixed_no {X D : Type*} [Fintype X] (hs : 0 < Fintype.card X)
    (α : ℝ) (_ha : 1 < α) (ni : Nonintegral α)
    (bad : ¬ Allowed (Fintype.card X) α) (P : Set (List D)) :
    ¬ ∀ x : List X, Original α x ↔ Matches P x := by
  have s2 : 2 ≤ Fintype.card X := by
    by_contra h
    exact bad (Or.inl (by omega))
  rcases lt_or_gt_of_ne (different α ni) with lt | gt
  · have s3 : 3 ≤ Fintype.card X := by
      by_contra h
      exact bad (Or.inr (Or.inl ⟨by omega,lt⟩))
    apply exact_negative s3 α _ lt P
    exact lt_of_not_ge fun h => bad (Or.inr (Or.inr ⟨s3,h⟩))
  · exact high s2 α gt ni P

theorem fixed_finite (X : Type*) [Fintype X] (hs : 0 < Fintype.card X)
    (α : ℝ) (ha : 1 < α) (ni : Nonintegral α) :
    FiniteSolution X α ↔ Allowed (Fintype.card X) α := by
  constructor
  · rintro ⟨ps,_,h⟩
    by_contra bad
    exact fixed_no hs α ha ni bad {p | p ∈ ps} h
  · rintro (one|⟨two',lt⟩|⟨_,le⟩)
    · exact unary one α ha
    · exact two two' α ha lt
    · exact small hs α ha le

/-- All nonintegral real exponents > 1 and all nonempty finite alphabets.
The positive direction uses at most three available variable names.
The negative direction above places no bound on the variable type. -/
theorem fixed (X : Type*) [Fintype X] (hs : 0 < Fintype.card X)
    (α : ℝ) (ha : 1 < α) (ni : Nonintegral α) :
    (∃ P : Set Word, (∀ p ∈ P, p ≠ []) ∧
      ∀ x : List X, Original α x ↔ Matches P x) ↔ Allowed (Fintype.card X) α := by
  constructor
  · rintro ⟨P,_,h⟩
    by_contra bad
    exact fixed_no hs α ha ni bad P h
  · intro ok
    obtain ⟨ps,nonempty,h⟩ := (fixed_finite X hs α ha ni).mpr ok
    exact ⟨{p | p ∈ ps},nonempty,h⟩

#print axioms Circular.high
#print axioms Circular.fixed_no
#print axioms Circular.fixed_finite
#print axioms Circular.fixed
#print axioms Circular.universal
end Circular



namespace Circular
open Shallit SourceAudit

theorem renameMatch {D X Y : Type*} {P : Set (List D)} {x : List X}
    (f : X → Y) (h : Matches P x) : Matches P (x.map f) := by
  obtain ⟨p,hp,g,hg,u,v,rfl⟩ := h
  refine ⟨p,hp,fun a => (g a).map f,fun a => ?_,u.map f,v.map f,?_⟩
  · simpa using hg a
  · simp only [List.map_append,List.map_flatMap]

/-- Optional extension if an arbitrary infinite target alphabet is allowed. -/
theorem infinite_no {X D : Type*} [Infinite X] (α : ℝ) (ha : 1 < α)
    (ni : Nonintegral α) (P : Set (List D)) :
    ¬ ∀ x : List X, Original α x ↔ Matches P x := by
  intro h
  obtain ⟨s,hs,bad⟩ := universal α ha ni P
  let _ : Nonempty (Fin s) := ⟨⟨0,by omega⟩⟩
  let f : Fin s → X := fun a => Infinite.natEmbedding X a.val
  have inj : Function.Injective f := fun _ _ e =>
    Fin.ext ((Infinite.natEmbedding X).injective e)
  apply bad
  intro x
  rw [← bridge,← power_map α x f inj,bridge,h]
  constructor
  · intro hm
    have t := renameMatch (Function.invFun f) hm
    have q : Function.invFun f ∘ f = id := funext (Function.leftInverse_invFun inj)
    simpa only [List.map_map,q,List.map_id] using t
  · exact renameMatch f

theorem empty_yes (X : Type*) [IsEmpty X] (α : ℝ) : FiniteSolution X α := by
  refine ⟨[], by simp, fun x => ?_⟩
  rw [← bridge]
  cases x with
  | nil =>
    constructor
    · rintro ⟨i,p,l,hp,hl,h,_⟩
      simp only [List.length_nil] at h
      omega
    · rintro ⟨p,hp,_⟩
      exact False.elim (List.not_mem_nil hp)
  | cons a _ => exact isEmptyElim a

#print axioms Circular.infinite_no
#print axioms Circular.empty_yes
end Circular

