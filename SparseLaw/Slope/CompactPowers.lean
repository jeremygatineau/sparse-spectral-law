module

public import SparseLaw.Slope.InteriorPowers
public import SparseLaw.Slope.CubicMoments

@[expose] public section


/-! # A common exponent on compact subsets of the positive window

The compact set may meet the degree-one side. A failing sequence for
powers tending to zero would have a limit point where one strictly
positive power works, a contradiction. The same constant then passes
to the critical laws by truncation.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open Stationary Stationary.Tree PoissonLaw

lemma twoPowers.smaller {z : RealLaw} {a r K : ℝ} (H : twoPowers z r K)
    (h : ∀ᵐ y ∂z.law, 0 < y) (u : a ∈ Ioc (0:ℝ) r) : twoPowers z a (2*K) := by
  have B (b : ℝ) (j : -r ≤ b) (l : b ≤ r) : BoundedPower z b (2*K) := by
    have M : ∀ᵐ y ∂z.law, ‖y^b‖ ≤ y^r+y^(-r) := by
      filter_upwards [h] with y p
      rw [Real.norm_of_nonneg (Real.rpow_nonneg p.le _)]
      rcases le_total 1 y with w|w
      · exact (Real.rpow_le_rpow_of_exponent_le w l).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg p.le _))
      exact (Real.rpow_le_rpow_of_exponent_ge p w j).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg p.le _))
    have I := H.1.1.add H.2.1
    refine ⟨I.mono' (by fun_prop) M,?_⟩
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le I M).trans ?_)
    rw [integral_add' H.1.1 H.2.1,two_mul]
    exact add_le_add H.1.2 H.2.2
  exact ⟨B a (by linarith [u.1,u.2]) u.2,B (-a) (by linarith [u.2]) (by linarith [u.1,u.2])⟩

def interiorWindow := {w : ℝ × ℝ | 1 ≤ w.1 ∧ 0 < w.2 ∧ (w.1-1)*w.2 < 1}

lemma path_powers {d x : ℝ} (h : (d,x) ∈ interiorWindow)
    {D : ℕ → ℝ≥0} {p : ℕ → Price} (hd : ∀ n, 1 < (D n:ℝ))
    (L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 d))
    (P : Tendsto (fun n => (1-(p n:ℝ))/((D n:ℝ)-1)) atTop (𝓝 x)) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∀ᶠ n in atTop, twoPowers (liveLaw (hd n) (p n)) r K := by
  obtain ⟨j,k,m⟩ : 1 ≤ d ∧ 0 < x ∧ (d-1)*x < 1 := h
  rcases j.eq_or_lt with e|e
  · subst d
    let W : Critical x := ⟨D,p,hd,L,k,P⟩
    have c : Tendsto (fun r : ℝ => r*|x-1|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const |x-1|
    obtain ⟨r,a,b⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 1 from Ioc_mem_nhdsGT one_pos).and
      (c.eventually (gt_mem_nhds one_pos))).exists
    exact ⟨r,a,W.moments a b⟩
  let q : Price := ⟨1-(d-1)*x,sub_pos.mpr m,sub_lt_self _ (mul_pos (sub_pos.mpr e) k)⟩
  have T : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 (q:ℝ)) := by
    refine (((L.sub_const 1).mul P).const_sub 1).congr fun n => ?_
    rw [mul_div_cancel₀ _ (sub_pos.mpr (hd n)).ne',sub_sub_cancel]
  have g := Real.coe_toNNReal d (zero_lt_one.trans e).le
  exact interior_powers (d := d.toNNReal) (by rwa [g]) hd (by rwa [g]) q T

variable {S : Set (ℝ × ℝ)}

theorem compact_powers (C : IsCompact S) (h : S ⊆ interiorWindow) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ),
      (∀ (d : ℝ≥0) (hd : 1 < (d:ℝ)) (q : Price),
        ((d:ℝ),(1-(q:ℝ))/((d:ℝ)-1)) ∈ S → twoPowers (liveLaw hd q) r K) ∧
      ∀ x, ∀ hx : ((1:ℝ),x) ∈ S, twoPowers (cubicLaw (h hx).2.1) r K := by
  have U : ∃ r ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ (w : ℝ × ℝ), w ∈ S → ∀ (d : ℝ≥0) (hd : 1 < (d:ℝ)) (q : Price),
        |(d:ℝ)-w.1| < δ → |(1-(q:ℝ))/((d:ℝ)-1)-w.2| < δ → twoPowers (liveLaw hd q) r K := by
    by_contra! bad
    let e := fun n : ℕ => 1/((n:ℝ)+1)
    have l : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have i (n : ℕ) : e n ∈ Ioc (0:ℝ) 1 :=
      ⟨by unfold e; positivity,div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (by positivity)⟩
    choose w j D hd q A B J using fun n : ℕ => bad (e n) (i n) ((n:ℝ)+1) (by positivity) (e n) (i n).1
    obtain ⟨⟨d,x⟩,u,φ,m,V⟩ := C.tendsto_subseq j
    have L {f g : ℕ → ℝ} {a : ℝ} (v : Tendsto (g ∘ φ) atTop (𝓝 a))
        (p : ∀ n, |f n-g n| < e n) : Tendsto (f ∘ φ) atTop (𝓝 a) := by
      have t : Tendsto (fun n => f n-g n) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => (p n).le) l
      simpa only [Function.comp_def,zero_add,sub_add_cancel] using (t.comp m.tendsto_atTop).add v
    obtain ⟨r,p,K,_,H⟩ := path_powers (D := D ∘ φ) (p := q ∘ φ) (h u) (fun n => hd (φ n))
      (L (g := fun n => (w n).1) V.fst_nhds A) (L (g := fun n => (w n).2) V.snd_nhds B)
    obtain ⟨n,b,t,y⟩ := (H.and (((l.comp m.tendsto_atTop).eventually (gt_mem_nhds p.1)).and
      ((tendsto_natCast_atTop_atTop.comp m.tendsto_atTop).eventually (eventually_ge_atTop (2*K))))).exists
    exact J (φ n) ((b.smaller (live_spec (hd _) (q _)).active ⟨(i _).1,t.le⟩).mono
      (y.trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨r,p,K,k,δ,b,H⟩ := U
  refine ⟨r,p,K,k,fun d hd q j => H _ j d hd q (by simpa) (by simpa),fun x hx => ?_⟩
  obtain ⟨P,E⟩ := Critical.exists_path (show 0 < x from (h hx).2.1)
  have T : ∀ᶠ n in atTop, twoPowers (P.z n) r K := by
    filter_upwards [P.eps_limit.eventually (gt_mem_nhds b)] with n j
    refine H _ hx _ (P.hd n) (P.p n) (by change |P.ε n| < δ; rwa [abs_of_pos (P.eps n)]) ?_
    rw [show (1-(P.p n:ℝ))/((P.d n:ℝ)-1) = x from E n,sub_self,abs_zero]
    exact b
  have R n := (P.split n).active
  have A := cubic_pos (h hx).2.1
  exact ⟨BoundedPower.limit p.1.ne' A R P.live_logs (T.mono fun _ w => w.1),
    BoundedPower.limit (neg_ne_zero.mpr p.1.ne') A R P.live_logs (T.mono fun _ w => w.2)⟩

end SparseLaw.Slope.Survival
