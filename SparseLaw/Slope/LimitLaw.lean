module

public import SparseLaw.Slope.TaylorLawDensity
public import SparseLaw.Slope.CornerFirst
public import SparseLaw.Slope.FixedWindow
public import SparseLaw.Slope.PositiveDerivative
public import SparseLaw.Slope.WindowSecant
public import SparseLaw.Slope.JointUnique
public import SparseLaw.Agenda.ZeroAtom
public import SparseLaw.Slope.BoundaryCoefficients
public import SparseLaw.Slightly.Atom
public import SparseLaw.Slightly.CriticalFace
public import SparseLaw.Flow.NonzeroMass
public import Verified

@[expose] public section


/-! # The limiting law as an object

For every d > 1 the empirical eigenvalue laws converge weakly in probability to
one deterministic law. This is known: existence is Theorem 1.1 of Sah, Sahasrabudhe,
Sawhney, arXiv:2310.17635v2, and Coste, Zhu prove existence and uniqueness in Lean,
PALOMAR-2026-12-18-000135. `spectralLaw` is that law.
The theorems of the other files take any family of probability measures
satisfying `ModelEdge.Weak`. Here they are read at the law itself, so that the
statements assume only d > 1. -/
open MeasureTheory Set Filter Topology Asymptotics Finset
open scoped NNReal ENNReal ContDiff BoundedContinuousFunction
noncomputable section
namespace SparseLaw.LimitLaw
open SpectralEdge SpectralEdge.ModelEdge Agenda Flow MatrixEdge PlanarEdge Slightly RadialTaylor Slope.LogInsert.Nodes
variable {d : ℝ≥0}

/-- The limiting eigenvalue law of A at mean degree d > 1. Its value at d ≤ 1 is not used. -/
def law (d : ℝ≥0) : Measure ℂ :=
  if h : 1 < (d:ℝ) then spectralLaw h else Measure.dirac 0

lemma law_eq (hd : 1 < (d:ℝ)) : law d = spectralLaw hd := dite_eq_left hd

instance (d : ℝ≥0) : IsProbabilityMeasure (law d) := by
  unfold law
  split <;> infer_instance

/-- The matrices converge to `law d`. -/
theorem weak (hd : 1 < (d:ℝ)) : ModelEdge.Weak d (law d) :=
  law_eq hd ▸ spectralWeak hd

/-- Nothing else is a limit. -/
theorem eq_law (hd : 1 < (d:ℝ)) {ν : Measure ℂ} [hν : IsProbabilityMeasure ν]
    (h : ModelEdge.Weak d ν) : ν = law d :=
  (SpectralEdge.Verified.unique_limit hd).unique ⟨hν,h⟩ ⟨inferInstance,weak hd⟩

private lemma all (d : ℝ≥0) (hd : 1 < (d:ℝ)) : ModelEdge.Weak d (law d) := weak hd

/-- **The nonzero mass at a fixed degree d > 1.** The largest fraction of vertices covered
by disjoint directed cycles and the fraction of nonzero eigenvalues converge in probability
to 1 - μ({0}). Circles of positive radius have no mass. -/
theorem nonzero_mass (hd : 1 < (d:ℝ)) :
    (∀ δ > 0, Tendsto (fun n => (Bernoulli.law d n).real
      {A | δ < |(packing (Agenda.Edge A) : ℝ)/n - (1 - (law d).real {0})|}) atTop (𝓝 0)) ∧
    (∀ δ > 0, Tendsto (fun n => (Bernoulli.law d n).real
      {A | δ < |(#{i | eig A i ≠ 0} : ℝ)/n - (1 - (law d).real {0})|}) atTop (𝓝 0)) ∧
    ∀ r : ℝ, 0 < r → law d {z : ℂ | ‖z‖ = r} = 0 :=
  let h := Flow.nonzero_mass hd (weak hd)
  ⟨h.1,h.2.1,h.2.2.2.2.2⟩

/-- **The nonzero mass as a flow.** 1 - μ({0}) is the largest expected throughput of a flow on the
two-sided Poisson tree. It is attained by a symmetric rule that ignores the orders of all lists. -/
theorem largest_flow (hd : 1 < (d:ℝ)) :
    (∃ s f, IsFlow d s f ∧ (∀ e, f e.swap = f e) ∧ Unordered f ∧
      (∫ w, 1 - s w ∂roots d) = 1 - (law d).real {0}) ∧
    ∀ s f, IsFlow d s f → (∫ w, 1 - s w ∂roots d) ≤ 1 - (law d).real {0} :=
  let h := Flow.nonzero_mass hd (weak hd)
  ⟨h.2.2.1,h.2.2.2.1⟩

/-- **The mass at zero exceeds what the giant explains.** Here s² is the limiting fraction of
vertices in the giant strong component. -/
theorem atom_lower (hd : 1 < (d:ℝ)) {s : ℝ} (s0 : 0 < s) (hs : s = 1-Real.exp (-(d*s))) :
    1-s^2+(d:ℝ)^2/2*Real.exp (-3*d)*s^3 ≤ (law d).real {0} := by
  refine le_of_eq_of_le ?_ (zero_atom_gain hd (weak hd) s0 hs)
  rw [poissonWeight,show (-3*(d:ℝ)) = -d+(-d+-d) by ring,Real.exp_add,Real.exp_add]
  simp only [Real.toNNReal_coe,Nat.factorial]
  push_cast
  ring

/-- The mass outside the origin is not much larger than the mass outside a disk of squared radius q < 1/d. -/
theorem mass_near_zero (hd : 1 < (d:ℝ)) {q : ℝ} (hq : 0 < q) (h : q < 1/(d:ℝ)) :
    (1-(law d).real {0}) * Real.log (1/(d*q)) ≤ (1-radial d (law d) q) * Real.log (1/q) := by
  have dp := zero_lt_one.trans hd
  have p : 0 < (d:ℝ)*q := mul_pos dp hq
  have u : (d:ℝ)*q < 1 := by rwa [lt_div_iff₀ dp,mul_comm] at h
  have e := Dimer.atom_le hd (weak hd) (Real.sqrt_pos.mpr p) (by rwa [Real.sqrt_lt' one_pos,one_pow])
  rw [Real.sq_sqrt p.le,div_mul_cancel_left₀ dp.ne',← Real.log_inv] at e
  rw [one_div,one_div,radial,ite_eq_right hq.not_gt]
  simpa only [mul_comm,MatrixEdge.radius] using e

/-- The distribution function starts from the mass at zero and is one from the circle on. -/
theorem radial_ends (hd : 1 < (d:ℝ)) :
    radial d (law d) 0 = (law d).real {0} ∧ ∀ q : ℝ, 1 ≤ q → radial d (law d) q = 1 := by
  have dp := zero_lt_one.trans hd
  constructor
  · rw [radial_eq dp]
    congr 1
    ext z
    simp only [mem_ofPred_eq,mem_singleton_iff,div_le_iff₀ dp,zero_mul]
    exact ⟨fun h => norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _))),
      fun h => by simp [h]⟩
  · exact (Stationary.model_taylor (MatrixEdge.model hd (weak hd)) hd).1

/-- The law is an atom at zero and a smooth positive density on the punctured disk. -/
theorem smooth_density (hd : 1 < (d:ℝ)) :
    ContDiffOn ℝ ∞ (fun z : ℂ => deriv (radial d (law d)) (‖z‖^2) / Real.pi)
      {z | 0 < ‖z‖ ∧ ‖z‖ < 1} ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → 0 < deriv (radial d (law d)) (‖z‖^2) / Real.pi) ∧
    normalized d (law d) = ENNReal.ofReal ((law d).real {0}) • Measure.dirac (0:ℂ) +
      (volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}).withDensity
        (fun z => ENNReal.ofReal (deriv (radial d (law d)) (‖z‖^2) / Real.pi)) :=
  (radial_ends hd).1 ▸ (Slope.smooth_density hd (weak hd)).2.2.2

/-- **The density up to the circle.** The radial distribution function is smooth on (0,1], one-sided at 1.
Its left derivative is positive, with a positive lower bound on [l,1] for every l > 0, and
equals 1 - 1/d at the circle. The density in the plane is this derivative at |w|² divided by π. -/
theorem density_to_circle (hd : 1 < (d:ℝ)) :
    ContDiffOn ℝ ∞ (radial d (law d)) (Set.Ioc 0 1) ∧
    (∀ q ∈ Set.Ioc (0:ℝ) 1, HasDerivWithinAt (radial d (law d))
      (derivWithin (radial d (law d)) (Set.Iic 1) q) (Set.Iic 1) q) ∧
    derivWithin (radial d (law d)) (Set.Iic 1) 1 = 1-1/(d:ℝ) ∧
    ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ c > 0, ∀ q ∈ Set.Icc l 1, c ≤ derivWithin (radial d (law d)) (Set.Iic 1) q :=
  ⟨(Slope.smooth_from_window (full_series all) hd).1,
    fun q hq => ((Slope.closed_slope hd (weak hd)).2 q hq).1,
    (Slope.left_slope hd (weak hd)).derivWithin (uniqueDiffWithinAt_Iic 1),
    fun _ h u => Slope.lower_closed hd (weak hd) h u⟩

/-- **The edge expansion.** 1 - F(1-h) = a₁h + a₂h² + a₃h³ + … to every order as h ↓ 0, with
coefficients given by a recursion in d alone. -/
theorem edge_series (hd : 1 < (d:ℝ)) :
    (∀ n : ℕ, (fun h => 1 - radial d (law d) (1-h) - ∑ k ∈ Finset.range (n+1), Stationary.edgeCoefficient d k * h^k)
      =O[𝓝[>] (0:ℝ)] fun h => h^(n+1)) ∧
    Stationary.edgeCoefficient d 0 = 0 ∧ Stationary.edgeCoefficient d 1 = ((d:ℝ)-1)/d ∧
    Stationary.edgeCoefficient d 2 = ((d:ℝ)+2)/(d*(d+1)) ∧
    Stationary.edgeCoefficient d 3 = -(5*(d:ℝ)^4+18*d^3+28*d^2+26*d+13)/(d*(d-1)*(d+1)^2*(d^2+d+1)) :=
  ⟨tailSeries_edgeCoefficient hd (weak hd),rfl,Stationary.edgeCoefficient_one hd,
    Stationary.edgeCoefficient_two hd,Stationary.edgeCoefficient_three hd⟩

/-- **The equation inside the disk.** For 0 < q < 1 the message equation X = V/(q+UV) at zero width,
with V and U independent Poisson(d) sums of copies of X divided by d, has exactly one law on [0,∞)
other than X = 0. The mean of q/(q+UV) is the radial distribution function at q. -/
theorem message_law (hd : 1 < (d:ℝ)) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ∃ a : PoissonLaw.RealLaw, (∀ m : Measure ℝ, Stationary.Fixed d q 0 m ∧ m ≠ Measure.dirac 0 ↔ m = a.law) ∧
      radial d (law d) q = ∫ z, q/(q+z.1*z.2) ∂PoissonLaw.inputPair d 0 a := by
  let x : Slope.Survival.Price := ⟨q,hq⟩
  let a := Slope.Survival.law hd x
  have S : Stationary.Fixed d q 0 a.law ∧ a.law ≠ Measure.dirac 0 := (Slope.Survival.spec hd x).1
  refine ⟨a,fun m => ⟨fun h => (Slope.Joint.exists_unique hd hq).unique h S,fun h => h ▸ S⟩,?_⟩
  rw [Slope.Survival.matches_radial hd (weak hd) x]
  refine integral_congr_ae ?_
  have n := Slope.Survival.input_nn d le_rfl S.1.nonneg
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae n,Measure.quasiMeasurePreserving_snd.ae n] with z i j
  simp only [Slope.LogInsert.Segment.read,max_eq_right (mul_nonneg i j)]
  rfl

/-- The rescaled mass near the circle converges to G as d ↓ 1. -/
theorem profile {x : ℝ} (hx : 0 < x) :
    Tendsto (fun w : ℝ × ℝ => tail law w.1 w.2) (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (G x)) :=
  Slightly.profile all hx

/-- **The nonzero mass near degree one**, 1 - μ({0}) ~ 2ε² at mean degree 1 + ε. -/
theorem nonzero_equivalent :
    (fun ε : ℝ => 1 - (law (1+ε).toNNReal).real {0}) ~[𝓝[>] 0] fun ε => 2*ε^2 :=
  Flow.nonzero_equivalent fun _ => weak

/-- **The deficit given a nonzero point.** Conditionally on w ≠ 0 the law of (1-|w|²)/ε
converges weakly to the probability measure on [0,∞) with distribution function G/2
(`Slightly.deficitLaw_Icc`). -/
theorem conditional_law (f : ℝ →ᵇ ℝ) :
    Tendsto (fun ε => ∫ x, f x ∂Slightly.deficit law ε) (𝓝[>] 0)
      (𝓝 (∫ x, f x ∂Slightly.deficitLaw)) :=
  Slightly.conditional_law (fun _ => weak) f

/-- **The radial law near the circle.** For d > 1 let T(d,x) = (1 - F(1-(d-1)x))/(d-1)², where F is the
distribution function of |w|² in units of √d, and let T(1,x) = G(x). On the set d ≥ 1, x ≥ 0, (d-1)x < 1
the function T is smooth in x, one-sided at x = 0. Each x derivative is jointly continuous.
The first is positive, and it equals 1/d at x = 0. -/
theorem window_smooth :
    (∀ z ∈ window, ContDiffWithinAt ℝ ∞ (fun x => radialWindow law (z.1,x)) (Set.Ici 0) z.2) ∧
    (∀ i : ℕ, ContinuousOn (fun z : ℝ × ℝ =>
      iteratedDerivWithin i (fun x => radialWindow law (z.1,x)) (Set.Ici 0) z.2) window) ∧
    (∀ z ∈ window, 0 < derivWithin (fun x => radialWindow law (z.1,x)) (Set.Ici 0) z.2) ∧
    ∀ d : ℝ, 1 ≤ d → derivWithin (fun x => radialWindow law (d,x)) (Set.Ici 0) 0 = 1/d := by
  have E := full_series all
  refine ⟨fun z hz => ?_,full_joint all,fun z hz => ?_,fun d hd => ?_⟩
  · let J := {x : ℝ | (z.1,x) ∈ window}
    have R (n i : ℕ) : ContDiffOn ℝ n (fun x => coefficients (radialWindow law) (z.1,x) i) J := by
      have u : UniqueDiffOn ℝ J := by
        have e : J = Set.Ici 0 ∩ {x | (z.1-1)*x < 1} := by ext x; simp [J,window,hz.1]
        rw [e]
        exact (uniqueDiffOn_Ici 0).inter (isOpen_lt (by fun_prop) continuous_const)
      have D (i : ℕ) (x : ℝ) (h : x ∈ J) := (E.derivative h i).mono (fun y (k : y ∈ J) => k.2.1)
      induction n generalizing i with
      | zero => exact contDiffOn_zero.mpr fun x h => (D i x h).continuousWithinAt
      | succ n ih =>
        push_cast
        exact (contDiffOn_succ_iff_derivWithin u).mpr
          ⟨fun x h => (D i x h).differentiableWithinAt,by simp,
            (contDiffOn_const.mul (ih (i+1))).congr fun x h => (D i x h).derivWithin (u x h)⟩
    have S : ContDiffOn ℝ ∞ (fun x => radialWindow law (z.1,x)) J :=
      (contDiffOn_infty.mpr fun n => R n 0).congr fun x h => (E.value _ h).symm
    refine (S z.2 hz).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (by fun_prop : Continuous fun x : ℝ => (z.1-1)*x) continuous_const).mem_nhds hz.2.2)]
      with x h k using ⟨hz.1,h,k⟩
  · obtain ⟨D,p⟩ := (window_first all).2 z hz
    rwa [D.derivWithin (uniqueDiffOn_Ici 0 _ hz.2.1)]
  · lift d to ℝ≥0 using zero_le_one.trans hd
    exact (Slope.window_slope (μ := law) hd fun h => weak h).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Taylor polynomials in x of every order, with uniform errors on compact subsets of the window. -/
theorem uniform_expansion (r : ℕ) {K : Set (ℝ × ℝ)} (c : IsCompact K) (p : K ⊆ window) :
    (∀ i : ℕ, ∃ M : ℝ, ∀ y ∈ K, |coefficients (radialWindow law) y i| ≤ M) ∧
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ t : ℝ, |t| < δ → move y t ∈ window →
      |radialWindow law (move y t) - ∑ i ∈ Finset.range (r+1), coefficients (radialWindow law) y i * t^i| ≤
        C * |t|^(r+1) :=
  full_expansion all r c p

/-- The increments of T in x have a positive lower bound, uniformly down to degree one. -/
theorem uniform_secants {D l u : ℝ} (hD : 1 ≤ D) (hl : 0 < l) (j : l ≤ u) (h : (D-1)*u < 1) :
    ∃ c > (0:ℝ), ∀ d ∈ Set.Icc (1:ℝ) D, ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc l u, x ≤ y →
      c*(y-x) ≤ radialWindow law (d,y)-radialWindow law (d,x) :=
  closed_secants all hD hl j h

/-- **The critical profile** increases strictly from zero to two, with derivatives 1, 3, -45 at zero. -/
theorem profile_shape :
    G 0 = 0 ∧ StrictMonoOn G (Set.Ici 0) ∧ Tendsto G atTop (𝓝 2) ∧ ContDiffOn ℝ ∞ G (Set.Ici 0) ∧
    iteratedDerivWithin 1 G (Set.Ici 0) 0 = 1 ∧ iteratedDerivWithin 2 G (Set.Ici 0) 0 = 3 ∧
    iteratedDerivWithin 3 G (Set.Ici 0) 0 = -45 := by
  have e : (fun x => radialWindow law (1,x)) = G := by funext x; simp [radialWindow]
  have S : ContDiffOn ℝ ∞ G (Set.Ici 0) := fun x hx => by
    simpa only [e] using window_smooth.1 (1,x) ⟨le_rfl,hx,by simp⟩
  refine ⟨G_zero,strictMonoOn_of_deriv_pos (convex_Ici 0) S.continuousOn fun x hx => ?_,
    G_infinity,S,critical_derivatives all⟩
  rw [interior_Ici] at hx
  exact profile_slope_positive all hx

/-- **The equation of the profile.** For x > 0 exactly one law on (0,∞) satisfies X = e^((x-1)S/3)·Y in law.
Here S is exponential of mean one, and independently Y is X₁+X₂ with probability 1/3 and (1/X₁+X₂)⁻¹ with
probability 2/3, for independent copies X₁, X₂ of X. For this law G(x) = 4 E[X₁X₂/(1+X₁X₂)]. -/
theorem profile_law {x : ℝ} (hx : 0 < x) :
    ∃ a : Measure ℝ≥0∞, (∀ m, Slightly.Fixed (x-1) m ↔ m = a) ∧ G x = 4 * ∫ z, fl z.1 z.2 ∂a.prod a :=
  ⟨fix (x-1),fun _ => ⟨fun h => h.eq_fix.symm,fun h => h ▸ fix_fixed hx⟩,rfl⟩

/-- All derivatives converge to those of G, uniformly on compact subsets of [0,∞). -/
theorem critical_uniform {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Set.Ici 0) (j : ℕ) :
    TendstoUniformlyOn (fun d x => iteratedDerivWithin j (fun y => radialWindow law (d,y)) (Set.Ici 0) x)
      (iteratedDerivWithin j G (Set.Ici 0)) (𝓝[>] 1) K :=
  Slightly.critical_uniform all hK hk j

/-- The density in the critical window converges to G', uniformly on compact subsets of [0,∞). -/
theorem uniform_density {K : Set ℝ} (k : IsCompact K) (p : K ⊆ Set.Ici 0) :
    TendstoUniformlyOn (fun d x => derivWithin (radial d.toNNReal (law d.toNNReal)) (Set.Iic 1)
      (1-(d-1)*x)/(d-1)) (derivWithin G (Set.Ici 0)) (𝓝[>] (1:ℝ)) K :=
  Slightly.uniform_density all k p

/-- The scaled edge coefficients converge to the Taylor coefficients of G. -/
theorem coefficient_limit (j : ℕ) : Tendsto (scaled j) (𝓝[>] 1)
    (𝓝 (iteratedDerivWithin j G (Set.Ici 0) 0 / j.factorial)) :=
  Slightly.coefficient_limit all j

theorem critical_expansion :
    (fun x => G x - (x + 3/2*x^2 - 15/2*x^3)) =O[𝓝[>] 0] fun x => x^4 :=
  Slightly.critical_expansion all

end SparseLaw.LimitLaw
