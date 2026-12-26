module

public import PeriodFibres.QuarticAppendix

public import PeriodFibres.QuarticHomotopy

@[expose] public section
namespace PeriodFibres.Quartic.Geometry
noncomputable section

/-- The third integral singular homology is finitely generated for every smooth branch equation. -/
theorem integral_finiteness (F : Equation) : Module.Finite ℤ (middle F) :=
  Homology.Subdivision.middle_finite_unconditional F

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
  let := integral_finiteness F
  let := plane_finite P
  let e := (Module.finBasis ℂ (Module.Dual ℂ P)).equivFun
  obtain ⟨hd,hc⟩ := period_lattice P span direct e
  exact ⟨_,e,hd,hc,⟨quotientCoordinates P e⟩⟩

end
end PeriodFibres.Quartic.Geometry

namespace PeriodFibres.Quartic.Geometry
open PeriodFibres.Quartic.IVHS

/-- Appendix A, fixed relations, variations and combined differential over ℚ. -/
theorem appendix_ranks :
    ((fixedBlock 0).mat.rank = 84 ∧ (formBlock 0).mat.rank = 31 ∧
      (differential 0).mat.rank = 115) ∧
    ((fixedBlock 1).mat.rank = 84 ∧ (formBlock 1).mat.rank = 34 ∧
      (differential 1).mat.rank = 118) :=
  ⟨IVHS.fermat, IVHS.mixed⟩

end PeriodFibres.Quartic.Geometry
