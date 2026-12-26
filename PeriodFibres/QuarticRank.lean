module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PeriodFibres.Quartic.IVHS
open Matrix
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ
abbrev Col := List (ℕ × ℤ)

def coeff (i : ℕ) : Col → ℤ
  | [] => 0
  | (j,a)::v => (if i = j then a else 0) + coeff i v

structure Sparse (m n : ℕ) where
  col : ℕ → Col
  den : ℕ := 1

variable {m n r : ℕ}
def Sparse.mat (A : Sparse m n) : Mat m n :=
  Matrix.of fun i j => (coeff i (A.col j) : ℚ) / (A.den : ℚ)

def scale (a : ℤ) (v : Col) : Col := v.map fun p => (p.1,a*p.2)

def applyCol (A : Sparse m r) : Col → Col
  | [] => []
  | (j,a)::v =>
    (if j < r then scale a (A.col j) else []) ++ applyCol A v

def mul (A : Sparse m r) (B : Sparse r n) : Sparse m n :=
  ⟨fun j => applyCol A (B.col j), A.den * B.den⟩

def plus (A B : Sparse m n) : Sparse m n :=
  ⟨fun j => scale B.den (A.col j) ++ scale A.den (B.col j), A.den * B.den⟩

def ident (n : ℕ) : Sparse n n := ⟨fun j => [(j,1)],1⟩
def zeroM (m n : ℕ) : Sparse m n := ⟨fun _ => [],1⟩

lemma coeff_append (i : ℕ) (u v : Col) :
    coeff i (u ++ v) = coeff i u + coeff i v := by
  induction u with
  | nil => simp [coeff]
  | cons p u ih => simp [coeff,ih,add_assoc]

lemma coeff_scale (i : ℕ) (a : ℤ) (v : Col) :
    coeff i (scale a v) = a * coeff i v := by
  induction v with
  | nil => simp [scale,coeff]
  | cons p v ih =>
    change coeff i ((p.1,a*p.2)::scale a v) = _
    simp [coeff,ih,mul_add,mul_ite]

lemma coeff_apply (A : Sparse m r) (i : ℕ) (v : Col) :
    coeff i (applyCol A v) = ∑ k : Fin r, coeff i (A.col k) * coeff k v := by
  induction v with
  | nil => simp [applyCol,coeff]
  | cons p v ih =>
    obtain ⟨j,a⟩ := p
    simp only [applyCol, coeff_append, ih, coeff, mul_add, Finset.sum_add_distrib]
    congr 1
    by_cases h : j < r
    · let t : Fin r := ⟨j,h⟩
      have e (k : Fin r) : (k.val = j) = (k = t) := propext (show k = t ↔ k.val = j from Fin.ext_iff).symm
      simp [h,coeff_scale,e,t,mul_comm]
    · have e (k : Fin r) : k.val ≠ j := by omega
      simp [h,e,coeff]

lemma mul_mat (A : Sparse m r) (B : Sparse r n) :
    (mul A B).mat = A.mat * B.mat := by
  ext i j
  simp only [Sparse.mat,mul,of_apply,coeff_apply,Matrix.mul_apply,Int.cast_sum,Nat.cast_mul,
    Int.cast_mul,div_mul_div_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]

lemma plus_mat (A B : Sparse m n) (ha : A.den ≠ 0) (hb : B.den ≠ 0) :
    (plus A B).mat = A.mat + B.mat := by
  ext i j
  simp only [Sparse.mat,plus,of_apply,Matrix.add_apply,coeff_append,coeff_scale,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rw [div_add_div _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  ring

lemma ident_mat : (ident n).mat = 1 := by
  ext i j
  simp [Sparse.mat,ident,coeff,Matrix.one_apply,Fin.ext_iff]

lemma zero_mat : (zeroM m n).mat = 0 := by
  ext i j
  simp [Sparse.mat,zeroM,coeff]

/-- Accumulate equal indices. No sortedness or support assumptions on inputs. -/
def put (j : ℕ) (a : ℤ) : Col → Col
  | [] => [(j,a)]
  | (k,b)::v => if j = k then (k,a+b)::v else (k,b)::put j a v

def collect : Col → Col
  | [] => []
  | (j,a)::v => put j a (collect v)

lemma coeff_put (i j : ℕ) (a : ℤ) (v : Col) :
    coeff i (put j a v) = (if i = j then a else 0) + coeff i v := by
  induction v with
  | nil => simp [put,coeff]
  | cons p v ih =>
    obtain ⟨k,b⟩ := p
    by_cases h : j = k
    · subst j
      by_cases e : i = k <;> simp [put,coeff,e,add_assoc]
    · simp [put,h,coeff,ih,add_left_comm]

lemma coeff_collect (i : ℕ) (v : Col) : coeff i (collect v) = coeff i v := by
  induction v with
  | nil => rfl
  | cons p v ih => simp [collect,coeff_put,ih,coeff]

def vanishes (v : Col) := (collect v).all fun p => p.2 == 0

lemma vanishes_sound (i : ℕ) (v : Col) (h : vanishes v = true) : coeff i v = 0 := by
  rw [← coeff_collect]
  unfold vanishes at h
  generalize collect v = w at *
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [coeff,h.1,ih h.2]

def same (A B : Sparse m n) : Bool :=
  A.den != 0 && B.den != 0 && (List.range n).all fun j =>
    vanishes (scale B.den (A.col j) ++ scale (-(A.den : ℤ)) (B.col j))

lemma same_eq (A B : Sparse m n) (h : same A B = true) : A.mat = B.mat := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne] at h
  ext i j
  have e := vanishes_sound i _ (h.2 j j.isLt)
  rw [coeff_append,coeff_scale,coeff_scale,neg_mul,← sub_eq_add_neg,sub_eq_zero] at e
  simp only [Sparse.mat,of_apply]
  apply (div_eq_div_iff (by exact_mod_cast h.1.1) (by exact_mod_cast h.1.2)).mpr
  rw [mul_comm, mul_comm _ (A.den : ℚ)]
  exact_mod_cast e

structure Witness (m n r : ℕ) where
  select : Sparse n r
  left : Sparse r m
  coords : Sparse r n

def verify (A : Sparse m n) (w : Witness m n r) : Bool :=
  let B := mul A w.select
  same (mul w.left B) (ident r) && same (mul B w.coords) A

theorem rank_checked (A : Sparse m n) (w : Witness m n r)
    (h : verify A w = true) : A.mat.rank = r := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp h
  have l := same_eq _ _ lo
  have u := same_eq _ _ hi
  rw [mul_mat,ident_mat] at l
  rw [mul_mat] at u
  apply le_antisymm
  · rw [← u]
    exact (rank_mul_le_left _ _).trans (by simpa using (mul A w.select).mat.rank_le_card_width)
  · have b := rank_mul_le_right w.left.mat (mul A w.select).mat
    rw [l,rank_one,mul_mat] at b
    simpa using b.trans (rank_mul_le_left _ _)

end PeriodFibres.Quartic.IVHS
