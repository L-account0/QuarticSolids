module

public import Mathlib.LinearAlgebra.Matrix.Rank

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

public import Mathlib.Algebra.Module.ZLattice.Basic

/-! Integral third homology of the weighted projective double cover.
The period statement takes its splitting as an explicit hypothesis. -/

@[expose] public section

namespace PeriodFibres.Quartic.Geometry
open MvPolynomial
noncomputable section

/-- Base coordinates on affine four-space. -/
abbrev Vec := Fin 4 → ℂ
/-- Polynomials in the four base coordinates. -/
abbrev Form := MvPolynomial (Fin 4) ℂ

/-- Smooth branch equations in the full affine coefficient space. -/
structure Equation where
  f : Form
  degree : f.IsHomogeneous 4
  regular : ∀ x : Vec, x ≠ 0 → eval x f = 0 →
    ∃ i, eval x (pderiv i f) ≠ 0

/-- Nonzero weighted homogeneous coordinates with weights (1,1,1,1,2).
The omitted vertex cannot satisfy the equation with nonzero z. -/
structure Cone (F : Equation) where
  x : Vec
  z : ℂ
  nonzero : x ≠ 0
  equation : z ^ 2 = eval x F.f

variable {F G : Equation}

/-- Weighted scalar equivalence on nonzero representatives. -/
def scaling (F : Equation) : Setoid (Cone F) where
  r u v := ∃ c : ℂ, c ≠ 0 ∧ v.x = c • u.x ∧ v.z = c ^ 2 * u.z
  iseqv := by
    constructor
    · intro u
      exact ⟨1,one_ne_zero,by simp,by simp⟩
    · rintro u v ⟨c,hc,hx,hz⟩
      exact ⟨c⁻¹,inv_ne_zero hc,by rw [hx,inv_smul_smul₀ hc],
        by rw [hz,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hc)]⟩
    · rintro u v w ⟨c,hc,hx,hz⟩ ⟨d,hd,hy,hw⟩
      exact ⟨d*c,mul_ne_zero hd hc,by rw [hy,hx,mul_smul],
        by rw [hw,hz,mul_pow,mul_assoc]⟩

/-- Complex points of the weighted projective double solid. -/
def Solid (F : Equation) := Quotient (scaling F)

end
end PeriodFibres.Quartic.Geometry

namespace PeriodFibres.Quartic.Geometry
noncomputable section
open CategoryTheory AlgebraicTopology

variable {F G : Equation}

/-- Inclusion of the affine cone into the coordinate space. -/
def coordinates (u : Cone F) : Vec × ℂ := (u.x,u.z)

/-- The subspace topology on representatives. -/
instance coneTopology (F : Equation) : TopologicalSpace (Cone F) :=
  TopologicalSpace.induced coordinates inferInstance

/-- Pass from a representative to its weighted projective point. -/
def project (u : Cone F) : Solid F := Quotient.mk (scaling F) u

/-- The quotient topology on complex points. -/
instance solidTopology (F : Equation) : TopologicalSpace (Solid F) :=
  TopologicalSpace.coinduced project inferInstance

/-- Singular homology in degree three with integral coefficients. -/
def middleFunctor : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)

/-- Integral singular homology of the double solid in degree three. -/
abbrev middle (F : Equation) := middleFunctor.obj (TopCat.of (Solid F))

/-- Complex-valued period functionals on integral three-cycles modulo boundaries. -/
abbrev Functionals (F : Equation) := middle F →ₗ[ℤ] ℂ
/-- Candidate subspace of period functionals. -/
abbrev Plane (F : Equation) := Submodule ℂ (Functionals F)

/-- Evaluation on an integral class, restricted to a specified subspace. -/
def periods (P : Plane F) : middle F →ₗ[ℤ] Module.Dual ℂ P where
  toFun x :=
    { toFun := fun f => f.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' x y := by ext f; exact map_add f.val x y
  map_smul' a x := by ext f; exact f.val.map_smul a x

/-- Group underlying the period quotient. Identifying P with the image of
the second Hodge filtration is a separate geometric obligation. -/
abbrev PeriodQuotient (P : Plane F) :=
  Module.Dual ℂ P ⧸ LinearMap.range (periods P)


/-- The third integral singular homology is finitely generated for every smooth branch equation. -/
theorem integral_finiteness (F : Equation) : Module.Finite ℤ (middle F) :=
  by sorry

/-- A subspace complementary to its conjugate yields a discrete period lattice
with compact quotient in complex coordinates. The identification is additive. -/
theorem compact_periods (F : Equation) (P : Plane F)
    (span : ∀ f : Functionals F, ∃ g h : P, ∀ x, f x = g.val x + star (h.val x))
    (direct : ∀ g h : P, (∀ x, g.val x + star (h.val x) = 0) → g = 0) :
    ∃ (n : ℕ) (e : Module.Dual ℂ P ≃ₗ[ℂ] (Fin n → ℂ)),
      let L := LinearMap.range ((e.restrictScalars ℤ).toLinearMap.comp (periods P))
      DiscreteTopology L ∧
      CompactSpace ((Fin n → ℂ) ⧸ L) ∧
      Nonempty (PeriodQuotient P ≃ₗ[ℤ] ((Fin n → ℂ) ⧸ L)) := by
  sorry

end
end PeriodFibres.Quartic.Geometry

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

end PeriodFibres.Quartic.IVHS

namespace PeriodFibres.Quartic.Geometry
open PeriodFibres.Quartic.IVHS

/-- Appendix A, fixed relations, variations and combined differential over ℚ. -/
theorem appendix_ranks :
    ((fixedBlock 0).mat.rank = 84 ∧ (formBlock 0).mat.rank = 31 ∧
      (differential 0).mat.rank = 115) ∧
    ((fixedBlock 1).mat.rank = 84 ∧ (formBlock 1).mat.rank = 34 ∧
      (differential 1).mat.rank = 118) :=
  by sorry

end PeriodFibres.Quartic.Geometry
