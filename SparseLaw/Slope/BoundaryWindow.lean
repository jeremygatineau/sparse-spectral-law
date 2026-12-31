module

public import SparseLaw.Slope.ConditionalJetScaling
public import SparseLaw.Slope.ConditionalJetFlux
public import SparseLaw.Slope.ConditionalJetObservable
public import SparseLaw.Slope.InteriorDensity
public import SparseLaw.Slope.TaylorLawSides

@[expose] public section


/-! # Every radial order through the joint corner

On the surviving tree the inward variable is w=(d−1)x/s. The radial
factor is s(1−r)/(d−1)², bounded by 8D. Take the limit at degree one
only at fixed nodes, before reconstructing derivatives.
-/
open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open SpectralEdge Slope Slope.Survival Slope.Survival.Corner Slope.LogInsert
open Parameters
variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

lemma radial_identity {D : ℝ≥0} (R : Family D) (i : Degree D) (x : ℝ)
    (h : Trial.Chosen i.property.1 D (widthFactor (degree i)*x)
      (R.Y (i,widthFactor (degree i)*x)) (R.t (i,widthFactor (degree i)*x))
      (R.δ (i,widthFactor (degree i)*x))) :
    radialWindow μ (i.val,x) = radialFactor (degree i) * R.expected (i,widthFactor (degree i)*x) := by
  have hd := i.property.1
  have p := (factors (degree i) i.property.2).2.2.1
  rcases h with ⟨a,b,_,_⟩|⟨T,e,t,_,A⟩
  · have z := (mul_eq_zero.mp a).resolve_left p.ne'
    have u : MatrixEdge.radial i.val (μ i.val) 1 = 1 :=
      (Stationary.model_taylor (MatrixEdge.model hd (hμ _ hd)) hd).1 1 le_rfl
    rw [Family.expected,b]
    simp [z,radialWindow,hd.ne',u,Trial.observe,Trial.flux]
  have q : (T.q:ℝ) = 1-((i.val:ℝ)-1)*x := by
    rw [T.price,← e]
    change 1-s i.val*(((i.val:ℝ)-1)/s i.val*x) = _
    rw [← mul_assoc,mul_div_cancel₀ _ (Trial.sp hd).ne']
  have l := matches_radial hd (hμ i.val hd) T.q
  simp only [radialWindow,hd.ne',ite_false,Real.toNNReal_coe,← q,l,Trial.residual_read A,
    Family.expected,t]
  change (degree i).mass * _ / _ = _
  rw [radialFactor,div_mul_eq_mul_div]
  rfl

theorem edge_bounds : Nodes.EdgeBounds (radialWindow μ) := by
  intro D cap n
  have dp := zero_lt_one.trans cap
  let d := D.toNNReal
  have de : (d:ℝ) = D := Real.coe_toNNReal D dp.le
  have hd : 1 < (d:ℝ) := by rwa [de]
  obtain ⟨R⟩ := family_exists hd
  obtain ⟨η,p,C,c,v⟩ := R.bounded hd n
  let A := Icc (0:ℝ) (η/D)
  let K := 8*D*D^n*C
  have k : 0 ≤ K := by unfold K; positivity
  have high (u : ℝ) (hu : u ∈ Ioc (1:ℝ) D) :
      BddSlopes K n A (fun x => radialWindow μ (u,x)) := by
    have e := Real.coe_toNNReal u (zero_lt_one.trans hu.1).le
    let i : Degree d := ⟨u.toNNReal,by rw [e,de]; exact hu⟩
    have id : (i.val:ℝ) = u := e
    have j : (degree i).d ≤ D := id.le.trans hu.2
    obtain ⟨a,b,r,s⟩ := factors (degree i) j
    have l : MapsTo (fun x => widthFactor (degree i)*x) A (Icc 0 η) := by
      intro x hx
      exact ⟨mul_nonneg r.le hx.1,(mul_le_mul_of_nonneg_right s hx.1).trans
        ((mul_comm _ _).trans_le ((le_div_iff₀ dp).mp hx.2))⟩
    have z := rescale c cap.le a.le r s l (v i).1
    have h : radialFactor (degree i)*D^n*C ≤ K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (by positivity)) c
    apply (rescale.enlarge z h).congr
    intro x hx
    rw [← id]
    exact (radial_identity hμ R i x ((v i).2 _ (l hx))).symm
  refine ⟨η/D,by positivity,K,k,fun u hu => ?_⟩
  rcases hu.1.eq_or_lt with a|a
  · subst u
    refine slopes_limit (f := fun z x => radialWindow μ (z,x))
      ((eventually_mem_set.mpr (Ioc_mem_nhdsGT cap)).mono high) ?_
    intro x hx
    have t : Tendsto (fun d : ℝ => (d,x)) (𝓝[>] 1) (𝓝 (1,x)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    have m : ∀ᶠ d : ℝ in 𝓝[>] 1, (d,x) ∈ RadialTaylor.window := by
      have w : Tendsto (fun d : ℝ => (d-1)*x) (𝓝[>] 1) (𝓝 0) := by
        simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)).sub_const 1).mul_const x
      filter_upwards [self_mem_nhdsWithin,w.eventually (gt_mem_nhds one_pos)]
        with d (j : 1 < d) b
      exact ⟨j.le,hx.1,b⟩
    exact (window_at_one hμ hx.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨t,m⟩)
  exact high _ ⟨a,hu.2⟩

end SparseLaw.Slightly.ConditionalJet
