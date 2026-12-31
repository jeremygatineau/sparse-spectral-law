module

public import SparseLaw.Slope.WeakMarks
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A uniform inverse in the weak topology of the live log marks

The reference law is an actual stationary law. Prices and positive
mark laws vary independently. The latter need no moment bound.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
open PoissonLaw Survival Probe
variable (b : Base)

def insertLaw (a : RealLaw) (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (p : ℝ) (hp : 0 < p) : Probe b :=
  let m := (mixture b.d 0 a).law
  let h : ∀ᵐ x ∂m, 0 ≤ x := input_nn b.d le_rfl ha
  ⟨p,hp,m.prod m,inferInstance,
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)⟩

variable {a : RealLaw} {p ε : ℝ} (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (hp : 0 < p)
  (h : Close a.law b.a.law ε) (e : 0 ≤ ε) (r : Rel ε p b.q)
include h e r

lemma compare {K : ℝ} (k : 0 ≤ K) (F : Probe b → ℝ × ℝ → ℝ)
    (m : ∀ P, Measurable (F P))
    (u : ∀ P z, 0 ≤ z.1 → 0 ≤ z.2 → |F P z| ≤ K)
    (v : ∀ {P Q : Probe b} {δ z y}, Similar P Q δ z y → |F P z - F Q y| ≤ K*δ) :
    let B := b.insertLaw a ha p hp
    |(∫ z, F B z ∂B.pair) - ∫ z, F b.probe z ∂b.pair| ≤ K*(2*b.d+1)*ε := by
  let B := b.insertLaw a ha p hp
  have A : Close (mixture b.d 0 a).law b.inputs (b.d*ε) := h.input b.dp ha b.law.nonneg
  have H := input_nn b.d le_rfl ha
  have G := input_nn b.d le_rfl b.law.nonneg
  have U : |(∫ z, F B z ∂B.pair) - ∫ z, F B z ∂b.pair| ≤ K*(b.d*ε+b.d*ε) :=
    Close.prod A A H G H G k (m B) (u B) fun δ l x y i j =>
      v ⟨l,Rel.refl l hp.le,i,j⟩
  have i (P : Probe b) : Integrable (F P) b.pair :=
    .of_bound (m P).aestronglyMeasurable K (b.nn.mono fun z z0 => u P z z0.1 z0.2)
  have V : |(∫ z, F B z ∂b.pair) - ∫ z, F b.probe z ∂b.pair| ≤ K*ε := by
    rw [← integral_sub (i B) (i b.probe),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K*ε) ?_).trans_eq (by simp)
    filter_upwards [b.nn] with z z0
    exact v ⟨e,r,Rel.refl e z0.1,Rel.refl e z0.2⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add U V).trans_eq (by ring))

def cost := 40*(b.d:ℝ)^2*(2*b.d+1)

theorem perturbed : b.Near (b.insertLaw a ha p hp) (b.cost*ε) := by
  have d := b.hd
  have D := b.dp
  have I : 14*b.d ≤ 40*(b.d:ℝ)^2 := by nlinarith
  have J : 34*(b.d:ℝ)^2 ≤ 40*(b.d:ℝ)^2 := by nlinarith
  have T : 20*b.d ≤ 40*(b.d:ℝ)^2 := by nlinarith
  refine ⟨fun f nf t ht => ?_,fun t ht => ?_,fun M m t ht => ?_⟩
  · refine b.compare ha hp h e r (K := 40*(b.d:ℝ)^2) (by positivity)
      (fun P => P.test f.val t) (fun P => P.mtest _ _) ?_ ?_
    · intro P z i j
      exact (P.test_bound _ ht ⟨i,j⟩).trans
        ((mul_le_of_le_one_right D.le (f.val_le.trans nf)).trans (by linarith))
    · intro P Q δ z y H
      exact ((H.bounds ht).1 f nf).trans (mul_le_mul_of_nonneg_right I H.pos)
  · refine b.compare ha hp h e r (K := 40*(b.d:ℝ)^2) (by positivity)
      (fun P => P.J t) (fun P => P.J_meas _) ?_ ?_
    · intro P z i j
      have a := P.J_range_at ht z ⟨i,j⟩
      exact (abs_of_nonneg a.1).trans_le (a.2.trans (by nlinarith))
    · intro P Q δ z y H
      exact (H.bounds ht).2.1.trans (mul_le_mul_of_nonneg_right J H.pos)
  · have W := b.compare ha hp h e r (K := 20*(1+M)) (by positivity)
      (fun P z => kernelW P.d P.q M t z.1 z.2) (fun P => P.k_meas _ _)
      (fun P z i j => by
        have a := kernelW_bounds P.dp P.hq i j ht m
        exact (abs_of_nonneg a.1).trans_le (a.2.trans (by linarith)))
      (fun H => (H.bounds ht).2.2 M m)
    rw [Probe.KW,KW,← mul_sub,abs_mul,abs_of_pos D]
    refine (mul_le_mul_of_nonneg_left W D.le).trans ?_
    unfold cost
    calc
      _ = (1+M)*(20*b.d*(2*b.d+1)*ε) := by ring
      _ ≤ _ := by gcongr

omit h e r in
lemma price_near (j : 0 < ε) : ∀ᶠ p in 𝓝 b.q, 0 < p ∧ Rel ε p b.q := by
  filter_upwards [lt_mem_nhds b.hq,Metric.tendsto_nhds.mp
      (Real.continuousAt_log b.hq.ne').tendsto _ j] with p h₀ t
  rw [Real.dist_eq] at t
  have i := Rel.exp_pair t.le
  rw [exp_log h₀,exp_log b.hq] at i
  exact ⟨h₀,i⟩

omit h e r in
theorem weak_inverse {s : ℝ} {z : RealLaw} (H : Split s b.a z) :
    ∃ C > (0:ℝ), ∀ᶠ w : ProbabilityMeasure ℝ × ℝ in 𝓝 (logLaw z,b.q),
      ∃ hw : 0 < w.2, ∀ γ ∈ Icc (0:ℝ) 1, ∀ y : C1, ∃! x : C1,
        (b.insertLaw _ (full_nn ⟨H.pos,H.le⟩ w.1) _ hw).system γ x = y ∧ ‖x‖ ≤ C*‖y‖ := by
  obtain ⟨δ,l,C,c,U⟩ := b.nearby_inverse
  have k : 0 < b.cost := by unfold cost; have := b.dp; positivity
  let ε := δ/b.cost
  have j : 0 < ε := div_pos l k
  have Z := b.price_near j
  have s' : s ∈ Ioc (0:ℝ) 1 := ⟨H.pos,H.le⟩
  refine ⟨C,c,?_⟩
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually (weak_close s' (logLaw z) j),
    continuous_snd.continuousAt.tendsto.eventually Z] with w G r
  rw [full_eq s' H] at G
  refine ⟨r.1,U _ ?_⟩
  have V := b.perturbed (full_nn s' w.1) r.1 G j.le r.2
  rwa [show b.cost*ε = δ from mul_div_cancel₀ _ k.ne'] at V

end SparseLaw.Slope.LogInsert.Base
