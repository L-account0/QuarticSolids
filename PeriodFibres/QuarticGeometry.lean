module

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


end
end PeriodFibres.Quartic.Geometry

namespace PeriodFibres.Quartic.Geometry
open MvPolynomial
noncomputable section

/-- Coordinates of the affine space of quartic forms. -/
abbrev QuarticIndex := {d : Fin 4 →₀ ℕ // d.degree = 4}

def coefficients (F : Equation) (i : QuarticIndex) : ℂ := F.f.coeff i.val

/-- Relative Zariski closed sets in the smooth locus. -/
def closed (S : Set Equation) : Prop :=
  ∃ equations : Set (MvPolynomial QuarticIndex ℂ), ∀ F,
    F ∈ S ↔ ∀ f ∈ equations, eval (coefficients F) f = 0

theorem coefficients_injective : Function.Injective coefficients := by
  rintro ⟨f,hf,sf⟩ ⟨g,hg,sg⟩ e
  have eq : f = g := by
    ext d
    by_cases h : d.degree = 4
    · exact congrFun e ⟨d,h⟩
    · rw [hf.coeff_eq_zero h,hg.coeff_eq_zero h]
  subst g
  rfl

def fermatForm : Form := ∑ i : Fin 4, X i ^ 4

theorem fermat_partial (x : Vec) (i : Fin 4) :
    eval x (pderiv i fermatForm) = 4 * x i ^ 3 := by
  unfold fermatForm
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [pderiv_X_of_ne h]
  · simp

def fermat : Equation where
  f := fermatForm
  degree := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 4)
  regular x hx _ := by
    by_contra! h
    apply hx
    funext i
    have hi := h i
    rw [fermat_partial] at hi
    exact ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp ((mul_eq_zero.mp hi).resolve_left (by norm_num)))

variable {F G : Equation}

theorem nonsingular (u : Cone F) :
    2 * u.z ≠ 0 ∨ ∃ i, eval u.x (pderiv i F.f) ≠ 0 := by
  by_cases h : u.z = 0
  · exact Or.inr (F.regular u.x u.nonzero (by rw [← u.equation,h]; simp))
  exact Or.inl (mul_ne_zero (by norm_num) h)

/-- The deck involution on the cone. -/
def deck (u : Cone F) : Cone F :=
  ⟨u.x,-u.z,u.nonzero,by rw [neg_sq,u.equation]⟩

theorem quartic_scale (F : Equation) (x : Vec) (c : ℂ) :
    eval (c • x) F.f = c ^ 4 * eval x F.f := by
  rw [eval_eq,eval_eq x,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have deg : d.degree = 4 := by
    by_contra h
    exact (mem_support_iff.mp hd) (F.degree.coeff_eq_zero h)
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,deg]
  ac_rfl

theorem same_fibre (u v : Cone F) (c : ℂ) (hc : c ≠ 0)
    (hx : v.x = c • u.x) :
    Quotient.mk (scaling F) v = Quotient.mk (scaling F) u ∨
    Quotient.mk (scaling F) v = Quotient.mk (scaling F) (deck u) := by
  have h : v.z ^ 2 = (c ^ 2 * u.z) ^ 2 := by
    rw [v.equation,hx,quartic_scale,mul_pow,← pow_mul,u.equation]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e | e
  · left
    symm
    apply Quotient.sound
    exact ⟨c,hc,hx,e⟩
  · right
    symm
    apply Quotient.sound
    exact ⟨c,hc,hx,by change v.z = c ^ 2 * -u.z; rw [mul_neg,e]⟩

theorem branch_iff (u : Cone F) :
    Quotient.mk (scaling F) u = Quotient.mk (scaling F) (deck u) ↔
      eval u.x F.f = 0 := by
  rw [← u.equation, sq_eq_zero_iff]
  constructor
  · intro e
    obtain ⟨c,_,hx,hz⟩ := Quotient.exact e
    change u.x = c • u.x at hx
    change -u.z = c ^ 2 * u.z at hz
    have hc : c = 1 := by
      apply smul_left_injective ℂ u.nonzero
      exact hx.symm.trans (one_smul ℂ u.x).symm
    rw [hc,one_pow,one_mul] at hz
    have h : 2 * u.z = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hz
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro h
    apply Quotient.sound
    exact ⟨1,one_ne_zero,by simp [deck],by simp [deck,h]⟩

/-- A weighted linear change of coordinates identifying the equations. -/
structure Change (F G : Equation) where
  A : Vec ≃ₗ[ℂ] Vec
  b : ℂ
  unit : b ≠ 0
  compatible : ∀ x, eval (A x) G.f = b ^ 2 * eval x F.f

namespace Change

def onCone (c : Change F G) (u : Cone F) : Cone G where
  x := c.A u.x
  z := c.b * u.z
  nonzero := fun h => u.nonzero (c.A.injective (h.trans (map_zero c.A).symm))
  equation := by rw [mul_pow,u.equation,c.compatible]

def inverse (c : Change F G) : Change G F where
  A := c.A.symm
  b := c.b⁻¹
  unit := inv_ne_zero c.unit
  compatible y := by
    have e := c.compatible (c.A.symm y)
    rw [LinearEquiv.apply_symm_apply] at e
    rw [e, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ c.unit)]

def onSolid (c : Change F G) : Solid F → Solid G :=
  Quotient.map c.onCone (by
    rintro u v ⟨d,hd,hx,hz⟩
    exact ⟨d,hd,by change c.A v.x = d • c.A u.x; rw [hx,map_smul],
      by change c.b * v.z = d ^ 2 * (c.b * u.z); rw [hz,mul_left_comm]⟩)

def equiv (c : Change F G) : Solid F ≃ Solid G where
  toFun := c.onSolid
  invFun := c.inverse.onSolid
  left_inv := by
    intro u
    refine Quotient.inductionOn u ?_
    intro a
    apply Quotient.sound
    exact ⟨1,one_ne_zero,by simp [onCone,inverse],
      by simp [onCone,inverse,inv_mul_cancel_left₀ c.unit]⟩
  right_inv := by
    intro u
    refine Quotient.inductionOn u ?_
    intro a
    apply Quotient.sound
    exact ⟨1,one_ne_zero,by simp [onCone,inverse],
      by simp [onCone,inverse,mul_inv_cancel_left₀ c.unit]⟩

end Change

end
end PeriodFibres.Quartic.Geometry
