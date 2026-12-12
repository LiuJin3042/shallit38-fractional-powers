import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Fractional powers and nonerasing pattern languages below exponent two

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



