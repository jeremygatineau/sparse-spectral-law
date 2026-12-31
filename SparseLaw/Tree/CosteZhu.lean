module

public import TreeRadial
public import SparseLaw.Tree.Stationary

@[expose] public section


/-! # The Poisson tree of Coste and Zhu as a stationary law

Coste and Zhu's message x = `limit r η` on the Poisson tree is written in the units of the adjacency matrix.
With s = √d and r = s√q, the message s·x(sη) and the inputs u/s, v/s satisfy the stationary recursion with
parameters q and η (`normalized_law`). Only η > 0 is used: neither a limit of matrices nor the removal of the
regularizer. The law of an input is a Poisson mixture because the count and the subtrees of one side are
independent (`side_map` in the pinned library). -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace SparseLaw.MatrixEdge
open SpectralEdge SpectralEdge.TreeSpace Stationary PoissonMoments

variable {d : ℝ≥0} {q η : ℝ}

/-- The radius in the units of the adjacency matrix. -/
def radius (d : ℝ≥0) (q : ℝ) := Real.sqrt ((d:ℝ)*q)

/-- The two inputs at the root and the messages of the children, normalized. -/
def inputs (d : ℝ≥0) (q η : ℝ) : Inputs Ω :=
  let s := Real.sqrt d
  let x := limit (radius d q) (s*η)
  ⟨fun ω => branchSum (s*η) x false ω / s,
   fun ω => branchSum (s*η) x true ω / s,
   fun i ω => s * x (branch (true,i) ω)⟩

/-- The output of the normalized step is the normalized message. -/
theorem normalized_X (hd : 1 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    (inputs d q η).X q =ᵐ[law d] fun ω => Real.sqrt d *
      limit (radius d q) (Real.sqrt d * η) ω := by
  have hd0 := zero_lt_one.trans hd
  have sp : 0 < √(d:ℝ) := Real.sqrt_pos.mpr hd0
  have rp : 0 < radius d q := Real.sqrt_pos.mpr (mul_pos hd0 hq)
  filter_upwards [recursion hd rp (mul_pos sp he)] with ω hw
  have rr : radius d q ^ 2 = √(d:ℝ)^2*q := by
    rw [radius, Real.sq_sqrt (mul_pos hd0 hq).le, Real.sq_sqrt hd0.le]
  rw [hw, Star.msg, rr, Inputs.X]
  simp only [inputs]
  generalize branchSum _ _ false ω = u
  generalize branchSum _ _ true ω = v
  field_simp

/-- The tree is a stationary law of the recursion at every q > 0 and η > 0. -/
theorem normalized_law (hd : 1 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    Law (law d) d q η (inputs d q η) := by
  have hd0 := zero_lt_one.trans hd
  have sp : 0 < √(d:ℝ) := Real.sqrt_pos.mpr hd0
  let x := limit (radius d q) (√d*η)
  let f := fun ω => √(d:ℝ) * x ω
  have mx : Measurable x := limit_meas _ _
  have mf : Measurable f := measurable_const.mul mx
  -- both inputs are the same function of the count and the subtrees on their side
  let read := fun z : ℕ × (ℕ → Ω) => (√d*η + ∑ i ∈ Finset.range z.1, x (z.2 i)) / √d
  have mr : Measurable read := measurable_from_prod_countable_right fun n => by
    change Measurable fun y : ℕ → Ω => (√d*η + ∑ i ∈ Finset.range n, x (y i)) / √d
    fun_prop
  have eq : (inputs d q η).X q =ᵐ[law d] f := normalized_X hd hq he
  have idf : IdentDistrib f ((inputs d q η).X q) (law d) (law d) :=
    ⟨mf.aemeasurable, mf.aemeasurable.congr eq.symm, Measure.map_congr eq.symm⟩
  refine ⟨⟨(sides_independent d).comp mr mr, (sides_same d).comp mr, fun i => mf.comp (branch_meas (true,i)),
    (side_iid d true).comp (fun _ => f) (fun _ => mf),
    fun i => ((branch_law d (true,i)).comp mf).trans idf, ?_⟩, ?_⟩
  · have mk : Measurable fun ω (i : ℕ) => branch (true,i) ω := measurable_pi_iff.mpr fun i => branch_meas _
    have kids : (law d).map (fun ω (i : ℕ) => branch (true,i) ω) = Measure.infinitePi fun _ : ℕ => law d := by
      have := congrArg (Measure.map Prod.snd) (side_map d true)
      rwa [Measure.map_map measurable_snd (side_meas true), Measure.map_snd_prod, measure_univ, one_smul] at this
    change (law d).map (read ∘ side true) = _
    ext t ht
    rw [← Measure.map_map mr (side_meas true), side_map, Measure.map_apply mr ht, Measure.prod_apply (mr ht),
      lintegral_countable', Measure.sum_apply _ ht]
    refine tsum_congr fun n => ?_
    have e : input (inputs d q η).child η d n =
        (fun y => read (n,y)) ∘ fun ω (i : ℕ) => branch (true,i) ω := by
      ext ω
      simp only [input, inputs, read, Function.comp_apply, ← Finset.mul_sum, x]
      rw [mul_div_right_comm, Real.sqrt_div_self', add_div, mul_div_cancel_left₀ _ sp.ne']
      ring
    have mn : Measurable fun y => read (n,y) := mr.comp measurable_prodMk_left
    rw [smul_apply, smul_eq_mul, mul_comm, e, ← Measure.map_map mn mk, kids, Measure.map_apply mn ht,
      Real.toNNReal_coe]
    rfl
  · filter_upwards [eq] with ω hw
    rw [hw]
    exact (mul_pos sp (limit_bounds (Real.sqrt_pos.mpr (mul_pos hd0 hq)) (mul_pos sp he) ω).1).le

end SparseLaw.MatrixEdge
