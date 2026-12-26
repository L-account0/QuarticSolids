module

import all Mathlib.Analysis.Calculus.Implicit
public import PeriodFibres.QuarticCharts
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

@[expose] public section

namespace PeriodFibres.Quartic.Geometry
noncomputable section
open Topology Filter
open scoped Manifold ContDiff

abbrev ModelSpace := Fin 3 → ℂ
variable {F : Equation} {i j : Fin 4}

/-- Normalize the j-th base coordinate. The covering coordinate has weight two. -/
def switchTo (j : Fin 4) (p : Ambient) : Ambient :=
  ((p.1 j)⁻¹ • p.1, ((p.1 j)⁻¹)^2 * p.2)

theorem switch_analytic (j : Fin 4) (p : Ambient) (h : p.1 j ≠ 0) :
    AnalyticAt ℂ (switchTo j) p := by
  let X := ContinuousLinearMap.fst ℂ Vec ℂ
  let Z := ContinuousLinearMap.snd ℂ Vec ℂ
  let L : Ambient →L[ℂ] ℂ := (ContinuousLinearMap.proj j).comp X
  have a := (L.analyticAt p).inv h
  exact (a.smul (X.analyticAt p)).prod ((a.pow 2).mul (Z.analyticAt p))

theorem switch_eq (u : Cone F) (v : Patch F j) (h : project u = patchMap j v) :
    (coordinates u).1 j ≠ 0 ∧ switchTo j (coordinates u) = patchCoords v := by
  obtain ⟨c,hc,hx,hz⟩ := Quotient.exact h
  have h1 : c * u.x j = 1 := by
    change (c • u.x) j = 1
    rw [← hx,v.property]
  have hn : u.x j ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have he : c = (u.x j)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [he] at hx hz
  exact ⟨hn,Prod.ext hx.symm hz.symm⟩

/-- Chart data on its target, with the inverse recorded in normalized coordinates. -/
def CompatibleChart (e : OpenPartialHomeomorph (Solid F) ModelSpace) : Prop :=
  ∃ (i : Fin 4) (lift : ModelSpace → Ambient) (read : Ambient → ModelSpace),
    ∀ x ∈ e.target, AnalyticAt ℂ lift x ∧ AnalyticAt ℂ read (lift x) ∧
      read (lift x) = x ∧ ∃ u : Patch F i, patchCoords u = lift x ∧ patchMap i u = e.symm x

/-- An analytic ambient lift gives analytic expressions in both normalized charts. -/
theorem lifted_transition {G : Equation}
    {a : OpenPartialHomeomorph (Solid F) ModelSpace}
    {b : OpenPartialHomeomorph (Solid G) ModelSpace}
    (ha : CompatibleChart a) (hb : CompatibleChart b)
    (f : Solid F → Solid G) (hf : Continuous f)
    (T : Ambient → Ambient) (ht : ∀ p, AnalyticAt ℂ T p)
    (lift : ∀ u : Cone F, ∃ v : Cone G, coordinates v = T (coordinates u) ∧
      project v = f (project u))
    {x : ModelSpace} (hx : x ∈ a.target) (hx' : f (a.symm x) ∈ b.source) :
    AnalyticAt ℂ (b ∘ f ∘ a.symm) x := by
  obtain ⟨i,l,r,A⟩ := ha
  obtain ⟨j,m,s,B⟩ := hb
  have formula (y : ModelSpace) (hy : y ∈ a.target) (hy' : f (a.symm y) ∈ b.source) :
      (T (l y)).1 j ≠ 0 ∧ switchTo j (T (l y)) = m (b (f (a.symm y))) := by
    obtain ⟨u,hu,eu⟩ := (A y hy).2.2.2
    obtain ⟨v,hv,ev⟩ := (B _ (b.map_source hy')).2.2.2
    obtain ⟨w,hw,ew⟩ := lift u.val
    change coordinates u.val = l y at hu
    rw [← hu,← hw,← hv]
    exact switch_eq w v ((ew.trans (congrArg f eu)).trans (ev.trans (b.left_inv hy')).symm)
  have an : AnalyticAt ℂ s (switchTo j (T (l x))) := by
    rw [(formula x hx hx').2]
    exact (B _ (b.map_source hx')).2.1
  refine (an.comp (f := switchTo j ∘ T ∘ l)
    ((switch_analytic j _ (formula x hx hx').1).comp (f := T ∘ l)
      ((ht _).comp (A x hx).1))).congr ?_
  have hn := (hf.continuousAt.comp (a.symm.continuousAt hx)).preimage_mem_nhds
    (b.open_source.mem_nhds hx')
  filter_upwards [a.open_target.mem_nhds hx,hn] with y hy hy'
  simp only [Function.comp_apply,(formula y hy hy').2]
  exact (B _ (b.map_source hy')).2.2.1

theorem transition {a b : OpenPartialHomeomorph (Solid F) ModelSpace}
    (ha : CompatibleChart a) (hb : CompatibleChart b)
    {x : ModelSpace} (hx : x ∈ (a.symm.trans b).source) :
    AnalyticAt ℂ (b ∘ a.symm) x :=
  lifted_transition ha hb id continuous_id id (fun _ => analyticAt_id)
    (fun u => ⟨u,rfl,rfl⟩) hx.1 hx.2

private theorem package {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {V : Set Y} (ho : IsOpen U) (hv : IsOpen V) (c : U ≃ₜ V) (u : U) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = U ∧ e.target = V ∧
      ∀ v : V, e.symm v.val = (c.symm v).val := by
  classical
  let f := fun x => if h : x ∈ U then (c ⟨x,h⟩).val else (c u).val
  let g := fun y => if h : y ∈ V then (c.symm ⟨y,h⟩).val else u.val
  have hf (x : U) : f x.val = (c x).val := dite_eq_left x.property
  have hg (y : V) : g y.val = (c.symm y).val := dite_eq_left y.property
  refine ⟨{ toFun := f, invFun := g, source := U, target := V,
            open_source := ho, open_target := hv,
            map_source' := fun x h => (hf ⟨x,h⟩).symm ▸ (c ⟨x,h⟩).property,
            map_target' := fun y h => (hg ⟨y,h⟩).symm ▸ (c.symm ⟨y,h⟩).property,
            left_inv' := ?_, right_inv' := ?_, continuousOn_toFun := ?_,
            continuousOn_invFun := ?_ },rfl,rfl,hg⟩
  · intro x h
    rw [show f x = _ from hf ⟨x,h⟩,hg,c.symm_apply_apply]
  · intro y h
    rw [show g y = _ from hg ⟨y,h⟩,hf,c.apply_symm_apply]
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp c.continuous).congr (fun x => (hf x).symm)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp c.symm.continuous).congr (fun y => (hg y).symm)

private theorem assemble {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [CompleteSpace K] (t : K ≃L[ℂ] ModelSpace)
    (e : OpenPartialHomeomorph Ambient ((ℂ × ℂ) × K))
    (first : ∀ p, (e p).1 = equations F i p)
    (u : Patch F i) (hu : patchCoords u ∈ e.source)
    (ha : AnalyticAt ℂ e (patchCoords u))
    (hb : AnalyticAt ℂ e.symm (e (patchCoords u))) :
    ∃ a : OpenPartialHomeomorph (Solid F) ModelSpace,
      patchMap i u ∈ a.source ∧ CompatibleChart a := by
  let W := {p | AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm (e p)}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact hp.1.eventually_analyticAt.and
      (hp.1.continuousAt.eventually hp.2.eventually_analyticAt)
  let d := e.restrOpen W hw
  have hd : ∀ p, (d p).1 = equations F i p := first
  let U := sourcePatch d F i
  let V := kernelPatch d
  let f := (patch_open F i).toIsEmbedding.homeomorphImage U
  let c := localChart d hd
  let g := t.toHomeomorph.image V
  have hU : IsOpen U := d.open_source.preimage patchCoords_cont
  have hV : IsOpen V := d.open_target.preimage (continuous_const.prodMk continuous_id)
  have hmem : u ∈ U := ⟨hu,ha,hb⟩
  obtain ⟨a,hsrc,htgt,inv⟩ := package ((patch_open F i).isOpenMap U hU)
    (t.toHomeomorph.isOpenMap V hV) (f.symm.trans (c.trans g)) (f ⟨u,hmem⟩)
  refine ⟨a, hsrc.symm ▸ (show patchMap i u ∈ patchMap i '' U from ⟨u,hmem,rfl⟩),
    i,fun x => e.symm (0,t.symm x),fun p => t (e p).2,?_⟩
  intro x hx
  rw [htgt] at hx
  obtain ⟨k,hk,rfl⟩ := hx
  change AnalyticAt ℂ _ (t k) ∧ _
  have hk' : ((0 : ℂ × ℂ),k) ∈ d.target := hk
  have m : e.symm (0,k) ∈ W := (d.map_target hk').2
  have back : e (e.symm (0,k)) = (0,k) := d.right_inv hk'
  have ai : AnalyticAt ℂ e.symm (0,k) := back ▸ m.2
  refine ⟨?_,?_,?_,?_⟩
  · have h0 : AnalyticAt ℂ e.symm ((0 : ℂ × ℂ),t.symm (t k)) := by simpa using ai
    exact h0.comp (f := fun y => ((0 : ℂ × ℂ),t.symm y))
      (analyticAt_const.prod (t.symm.toContinuousLinearMap.analyticAt _))
  · change AnalyticAt ℂ (fun p => t (e p).2) (e.symm (0,t.symm (t k)))
    rw [t.symm_apply_apply]
    let S := ContinuousLinearMap.snd ℂ (ℂ × ℂ) K
    exact (t.toContinuousLinearMap.comp S).analyticAt _ |>.comp m.1
  · change t (e (e.symm (0,t.symm (t k)))).2 = t k
    rw [t.symm_apply_apply,back]
  · refine ⟨(c.symm ⟨k,hk⟩).val,?_,?_⟩
    · change e.symm (0,k) = e.symm (0,t.symm (t k))
      rw [t.symm_apply_apply]
    · have he := inv (g ⟨k,hk⟩)
      change a.symm (t k) = (f (c.symm (g.symm (g ⟨k,hk⟩)))).val at he
      rw [g.symm_apply_apply] at he
      exact he.symm

theorem chart_exists (y : Solid F) :
    ∃ a : OpenPartialHomeomorph (Solid F) ModelSpace, y ∈ a.source ∧ CompatibleChart a := by
  have hy : y ∈ ⋃ i, Set.range (patchMap (F := F) i) := by rw [patch_cover]; trivial
  obtain ⟨i,h⟩ := Set.mem_iUnion.mp hy
  obtain ⟨u,rfl⟩ := h
  obtain ⟨D,hD,onto⟩ := submersion u
  have dim : Module.finrank ℂ D.ker = Module.finrank ℂ ModelSpace := by
    have he := D.toLinearMap.finrank_range_add_finrank_ker
    rw [onto,finrank_top,Module.finrank_prod,Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card] at he
    norm_num at he
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  let t := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dim).some.toContinuousLinearEquiv
  have an := chart_analytic _ D hD onto
  exact assemble t (hD.implicitToOpenPartialHomeomorph _ _ onto) (fun _ => rfl)
    u (hD.mem_implicitToOpenPartialHomeomorph_source onto) an.1 an.2

instance solidAtlas (F : Equation) : ChartedSpace ModelSpace (Solid F) where
  atlas := {a | CompatibleChart a}
  chartAt x := (chart_exists x).choose
  mem_chart_source x := (chart_exists x).choose_spec.1
  chart_mem_atlas x := (chart_exists x).choose_spec.2

instance solidAnalytic (F : Equation) :
    IsManifold 𝓘(ℂ, ModelSpace) ω (Solid F) := by
  apply isManifold_of_contDiffOn
  intro a b ha hb x hx
  exact (transition (a := a) (b := b) ha hb (x := x) hx.1).contDiffAt.contDiffWithinAt

instance solidSecondCountable (F : Equation) : SecondCountableTopology (Solid F) := by
  let : SecondCountableTopology (Cone F) := TopologicalSpace.secondCountableTopology_induced _ _ coordinates
  exact (openProject F).secondCountableTopology

theorem Change.analytic {G : Equation} (c : Change F G) :
    ContMDiff 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) ω c.onSolid := by
  let T : Ambient →L[ℂ] Ambient :=
    (c.A.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℂ Vec ℂ)).prod (c.b • ContinuousLinearMap.snd ℂ Vec ℂ)
  intro x
  refine contMDiffAt_iff.mpr ⟨c.continuous_solid.continuousAt,?_⟩
  let a := chartAt ModelSpace x
  let b := chartAt ModelSpace (c.onSolid x)
  have hx : x ∈ a.source := mem_chart_source _ _
  have hy : c.onSolid (a.symm (a x)) ∈ b.source := by
    rw [a.left_inv hx]
    exact mem_chart_source _ _
  have h := lifted_transition (a := a) (b := b) (chart_mem_atlas ModelSpace x) (chart_mem_atlas ModelSpace (c.onSolid x))
    c.onSolid c.continuous_solid T T.analyticAt (fun u => ⟨c.onCone u,rfl,rfl⟩)
    (a.map_source hx) hy
  exact h.contDiffAt.contDiffWithinAt

theorem Change.biholomorphic {G : Equation} (c : Change F G) :
    ContMDiff 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) ω c.homeo ∧
    ContMDiff 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) ω c.homeo.symm :=
  ⟨c.analytic,c.inverse.analytic⟩

end
end PeriodFibres.Quartic.Geometry
