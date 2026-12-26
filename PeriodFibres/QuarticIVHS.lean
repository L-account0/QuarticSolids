module

public import PeriodFibres.QuarticRank

/-! Appendix A in sparse columns. A monomial is the base-eight numeral
whose digit i is the exponent of x_i. Products add without carries in
the degrees used here. All row and column numbers start at zero. -/
@[expose] public section
namespace PeriodFibres.Quartic.IVHS

def varCode (i : ℕ) := 8 ^ i
def exponent (w i : ℕ) := w / varCode i % 8
def wordsFrom : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | d+1, lo => (List.range 4).flatMap fun i =>
    if lo ≤ i then (wordsFrom d i).map (varCode i + ·) else []
def words (d : ℕ) := wordsFrom d 0
def pairs := (List.range 10).flatMap fun i =>
  ((List.range 10).filter (i ≤ ·)).map (i, ·)
def atD {α : Type} [Inhabited α] (l : List α) (i : ℕ) := l[i]?.getD default
def quart := atD (words 4)
def quad := atD (words 2)
def products := pairs.map fun (a,b) => quad a + quad b
def term := atD products
def pivot (w : ℕ) := products.idxOf w
def rest := (List.range 55).filter fun k => pivot (term k) != k
def free := (words 4).filter fun w => (List.range 4).all fun j => exponent w j ≤ 2

def multiply : Sparse 35 55 := ⟨fun j => [((words 4).idxOf (term j),1)],1⟩
def lift : Sparse 55 35 := ⟨fun j => [(pivot (quart j),1)],1⟩
def relations : Sparse 55 20 := ⟨fun j =>
  let k := atD rest j
  [(k,1),(pivot (term k),-1)],1⟩

def leading (k : ℕ) := varCode (k/4) + 3 * varCode (k%4)
def leads := (List.range 16).map leading
def crossTerm := varCode 0 + varCode 1 + varCode 2 + varCode 3
/-- x_i ∂_j on a monomial, k = 4i+j. -/
def deriv (w k : ℕ) : Col :=
  let a := exponent w (k%4)
  if a = 0 then [] else [((words 4).idxOf (w - varCode (k%4) + varCode (k/4)),a)]

/-- Derivatives of the four pure fourth powers and the mixed term. -/
def jac (c : ℤ) : Sparse 35 16 := ⟨fun k =>
  ((words 4).idxOf (leading k),4) :: scale c (deriv crossTerm k),1⟩
def quotient (c : ℤ) : Sparse 19 35 := ⟨fun j =>
  let w := quart j
  let k := leads.idxOf w
  if k < 16 then scale (-c) ((deriv crossTerm k).map fun p =>
    (free.idxOf (quart p.1),p.2)) else [(free.idxOf w,4)],4⟩
def sectionQ : Sparse 35 19 := ⟨fun j => [((words 4).idxOf (atD free j),1)],1⟩
def kernel (c : ℤ) : Sparse 55 36 := ⟨fun j =>
  if j < 20 then relations.col j else (mul lift (jac c)).col (j-20),1⟩
def project (c : ℤ) := mul (quotient c) multiply

/-- E_ab on both factors of a symmetric product, including squares. -/
def action (k : ℕ) : Sparse 55 55 := ⟨fun j =>
  let (u,v) := atD pairs j
  let f := fun a b => if a = k%10 then
    [(pairs.idxOf (min (k/10) b,max (k/10) b),(1 : ℤ))] else []
  f u v ++ f v u,1⟩
def frames (c : ℤ) (k : ℕ) := mul (project c) (mul (action k) (kernel c))
def variations (c : ℤ) (k : ℕ) := mul (quotient c) (⟨deriv (quart k),1⟩ : Sparse 35 16)

/-- Row-major flattening with an optional initial block of zero columns. -/
def flatten {m n : ℕ} (A : Sparse m n) (width offset : ℕ) : Col :=
  (List.range (width-offset)).flatMap fun j =>
    (A.col j).map fun p => (p.1 * width + (offset+j),p.2)
def fixedBlock (c : ℤ) : Sparse 380 100 :=
  ⟨fun k => flatten (frames c k) 20 0,4⟩
def formBlock (c : ℤ) : Sparse 304 35 :=
  ⟨fun k => flatten (variations c k) 16 0,4⟩
def differential (c : ℤ) : Sparse 684 135 := ⟨fun k =>
  if k < 100 then flatten (frames c k) 36 0
  else flatten (variations c (k-100)) 36 20,4⟩

def selector (xs : List ℕ) (j : ℕ) : Col :=
  let i := xs.idxOf j
  if i < xs.length then [(i,1)] else []
def selectI : Sparse 20 55 := ⟨selector rest,1⟩
def selectJ : Sparse 16 35 := ⟨fun j => selector (leads.map (words 4).idxOf) j,4⟩
def selectK : Sparse 36 55 := ⟨fun j =>
  scale 4 (selectI.col j) ++ ((mul selectJ multiply).col j).map fun p =>
    (20+p.1,p.2),4⟩

end PeriodFibres.Quartic.IVHS
