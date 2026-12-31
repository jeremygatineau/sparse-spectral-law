module

public import SparseLaw.Slope.JointStar
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Uniqueness of every nonzero stationary law at fixed degree

If upper tails differ, every coupling has positive mass on the same
ordered rectangle. The two row comparisons force a fixed decrease of
a bounded functional after one update. Apply this at a coupling near
the infimum. No compactness of a space of couplings is required.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open Real (log)
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Joint
open PoissonLaw Stationary Survival LogInsert
variable {a c : RealLaw} {u M t : ℝ}

lemma separate (n : ∀ᵐ x ∂c.law, 0 ≤ x) (e : c.law (Ici u) < a.law (Ici u)) :
    ∃ t M : ℝ, 0 < t ∧ t < u ∧ c.law.real (Ioi t) < a.law.real (Icc u M) := by
  have p : 0 < u := by
    by_contra! bad
    have h : c.law (Ici u) = 1 := (prob_compl_eq_zero_iff measurableSet_Ici).mp
      (ae_iff.mp (n.mono fun _ j => bad.trans j))
    exact e.not_ge (prob_le_one.trans_eq h.symm)
  let v (n : ℕ) := u-1/((n:ℝ)+1)
  have V : Tendsto v atTop (𝓝 u) := by
    simpa [v] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub u
  have l i : v i < u := sub_lt_self _ (by positivity)
  have E : (⋂ i, Ioi (v i)) = Ici u := by
    ext x
    simp only [mem_iInter,mem_Ioi,mem_Ici]
    exact ⟨fun h => le_of_tendsto' V (fun i => (h i).le),
      fun h i => (l i).trans_le h⟩
  have L := tendsto_measure_iInter_atTop (μ := c.law) (s := fun i => Ioi (v i))
    (fun _ => measurableSet_Ioi.nullMeasurableSet)
    (fun i j h => Ioi_subset_Ioi (by unfold v; gcongr)) ⟨0,measure_ne_top _ _⟩
  rw [E] at L
  obtain ⟨i,h,k⟩ := ((V.eventually (lt_mem_nhds p)).and (L.eventually (gt_mem_nhds e))).exists
  have G : (⋃ m : ℕ, Icc u (m:ℝ)) = Ici u := by
    ext x
    simp only [mem_iUnion,mem_Icc,mem_Ici]
    exact ⟨fun ⟨_,j,_⟩ => j,fun j => (exists_nat_ge x).imp fun _ b => ⟨j,b⟩⟩
  have T := tendsto_measure_iUnion_atTop (μ := a.law) (s := fun m : ℕ => Icc u (m:ℝ))
    (fun i j g => Icc_subset_Icc le_rfl (by exact_mod_cast g))
  rw [G] at T
  obtain ⟨m,f⟩ := (T.eventually (lt_mem_nhds k)).exists
  exact ⟨v i,m,h,l _,(ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr f⟩

lemma rectangle (π : Coupling a c) (p : 0 < u) :
    a.law.real (Icc u M) - c.law.real (Ioi t) ≤ π.law.real (region t u M) := by
  let A : Set Mark := Prod.fst ⁻¹' Icc u M
  let B : Set Mark := Prod.snd ⁻¹' Ioi t
  have sub : A ≤ᵐ[π.law] region t u M ∪ B := by
    filter_upwards [π.flags] with x hx h
    by_cases j : t < x.2
    · exact Or.inr j
    have w : 0 < x.1 := p.trans_le h.1
    exact Or.inl ⟨h,lt_of_le_of_ne hx.2.1 (fun e => w.ne' (hx.2.2.mpr e.symm)),le_of_not_gt j⟩
  have i : a.law.real (Icc u M) = π.law.real A := by
    rw [← π.left,measureReal_def,Measure.map_apply measurable_fst measurableSet_Icc]; rfl
  have j : c.law.real (Ioi t) = π.law.real B := by
    rw [← π.right,measureReal_def,Measure.map_apply measurable_snd measurableSet_Ioi]; rfl
  rw [i,j,sub_le_iff_le_add]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans (measureReal_union_le _ _)

variable {d : ℝ≥0} {q : ℝ} (hd : 0 < (d:ℝ)) (hq : 0 < q) (A : Fixed d q 0 a.law)
  (C : Fixed d q 0 c.law) (ia : Integrable log a.law) (ic : Integrable log c.law)
include hd hq A C ia ic

lemma tail_le (start : Nonempty (Coupling a c)) (u : ℝ) : a.law (Ici u) ≤ c.law (Ici u) := by
  by_contra! e
  obtain ⟨t,M,ht,hu,g⟩ := separate C.nonneg e
  let r := a.law.real (Icc u M) - c.law.real (Ioi t)
  let k := lower d q t u M
  let m := (poissonMeasure d).real {2} * (r*r) * ((poissonMeasure d).real {1} * r)
  have rp : 0 < r := sub_pos.mpr g
  have kp : 0 < k := lower_pos hd hq ht hu M
  have mp : 0 < m := mul_pos (mul_pos (Flow.degree_mass_pos hd _) (mul_pos rp rp))
    (mul_pos (Flow.degree_mass_pos hd _) rp)
  let S := hit (region t u M)
  have ms : MeasurableSet S := hit_meas region_meas
  have drop (π : Coupling a c) :
      k*m ≤ 2*(d:ℝ)*(potential d π-potential d (π.next hd hq A C)) := by
    have rπ : r ≤ π.law.real (region t u M) := rectangle π (ht.trans hu)
    have b : m ≤ (root d π.law).real S := by
      unfold S m
      rw [hit_mass region_meas]
      gcongr
    obtain ⟨i,j⟩ := decrease π hd hq A C ia ic
    let f := incident (charge d q)
    have L : Integrable (S.indicator (fun _ => k)) (root d π.law) :=
      (integrable_const _).indicator ms
    have J : ∀ᵐ w ∂root d π.law, S.indicator (fun _ => k) w ≤ f w + f w.swap := by
      filter_upwards [π.root_ok d] with w h
      change _ ≤ incident _ _ + incident _ _
      rw [← cancel h hd hq]
      have z := row_nn w.swap ⟨h.2,h.1⟩ hd hq
      by_cases wS : w ∈ S
      · rw [indicator_of_mem wS]
        exact le_add_of_le_of_nonneg (star_cost hd hq ht hu h wS) z
      rw [indicator_of_notMem wS]
      exact add_nonneg (row_nn _ h hd hq) z
    have B := integral_mono_ae L (i.add i.swap) J
    rw [integral_indicator_const _ ms,smul_eq_mul,integral_add' i i.swap] at B
    have Z : (∫ z, (incident (charge d q) ∘ Prod.swap) z ∂root d π.law) =
        ∫ z, incident (charge d q) z ∂root d π.law := integral_prod_swap _
    rw [Z,j] at B
    exact (mul_le_mul_of_nonneg_left b kp.le).trans (by linarith)
  let T := range (potential d (a := a) (c := c))
  have b : BddBelow T := by
    refine ⟨-size a c,?_⟩
    rintro _ ⟨π,rfl⟩
    exact (abs_le.mp (term_integral π π hd ia ic).2).1
  obtain ⟨π⟩ := start
  have n : T.Nonempty := ⟨_,mem_range_self π⟩
  have j : 0 < k*m/(2*(d:ℝ)) := by positivity
  obtain ⟨_,⟨σ,rfl⟩,l⟩ := exists_lt_of_csInf_lt n (lt_add_of_pos_right (sInf T) j)
  have h := csInf_le b (mem_range_self (σ.next hd hq A C))
  have r : k*m/(2*(d:ℝ)) ≤ potential d σ - potential d (σ.next hd hq A C) := (div_le_iff₀ (show 0 < 2*(d:ℝ) by positivity)).mpr (by
    rw [mul_comm _ (2*(d:ℝ))]; exact drop σ)
  linarith

omit hd hq A C ia ic in
theorem unique (h : 1 < (d:ℝ)) (p : 0 < q) (u : Candidate d q a) (v : Candidate d q c) :
    a.law = c.law := by
  obtain ⟨y,Y⟩ := live_exists h p u.1 u.2
  obtain ⟨z,Z⟩ := live_exists h p v.1 v.2
  let B : Base := ⟨d,q,a,h,p,u.1,u.2⟩
  let D : Base := ⟨d,q,c,h,p,v.1,v.2⟩
  exact Measure.ext_of_Ici a.law c.law fun r => le_antisymm
    (tail_le B.dp p u.1 v.1 B.log_int D.log_int (start Y Z) r)
    (tail_le B.dp p v.1 u.1 D.log_int B.log_int (start Z Y) r)

omit hd hq A C ia ic in
theorem exists_unique (h : 1 < (d:ℝ)) (p : q ∈ Ioo (0:ℝ) 1) :
    ∃! m : Measure ℝ, Fixed d q 0 m ∧ m ≠ Measure.dirac 0 := by
  obtain ⟨a,G,_⟩ := selected h p
  refine ⟨a.law,G,?_⟩
  intro m F
  exact unique (a := ⟨m,F.1.prob⟩) (c := a) h p.1 F G

end SparseLaw.Slope.Joint
