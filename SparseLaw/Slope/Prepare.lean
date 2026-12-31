module

public import SparseLaw.Slope.Input
public import SparseLaw.Slope.PrepareResponse

@[expose] public section


/-! # Uniform neighborhoods of rounded stationary laws at positive widths -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw Filter Topology
open scoped NNReal

private lemma small_div {x y : ℝ} (hy : 0 < y) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → x/(n:ℝ) ≤ y :=
  eventually_atTop.mp ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0)).eventually (ge_mem_nhds hy))

/-- One ball works throughout the neighborhood, for every interpolation parameter. -/
theorem prepare_box {d : ℝ≥0} {l u : ℝ} (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ)<l)
    (hlu : l ≤ u) (hu : u < 1) : Nonempty (Box d l u) := by
  have dp := zero_lt_one.trans hd
  have up := ((one_div_pos.mpr dp).trans hl).trans_le hlu
  obtain ⟨a,M,ha,hM,n₁,tree⟩ := uniform_reference hd hl up hu 4
  obtain ⟨C,hC,inputs⟩ := input_estimates _ _ hd hM
  obtain ⟨c,e,δ₁,hc,hc',he,he',hδ₁,n₂,small⟩ := region_small hd hl up hu
  let D : Bounds := ⟨d,l,min c a,e,max M (1+C),hd,hl,hlu.trans_lt hu,lt_min hc ha,
    (min_le_left _ _).trans hc',he,he',hM.trans (le_max_left _ _)⟩
  have md : M ≤ D.M := le_max_left _ _
  have cd : 1+C ≤ D.M := le_max_right _ _
  obtain ⟨T,_,pick⟩ := D.control
  obtain ⟨m,δ₂,hm,hδ₂,n₃,large⟩ := region_large hd hl up hu T
  obtain ⟨A⟩ := pick m hm
  obtain ⟨δ,hδ,ok⟩ := A.admissible
  let ε := min δ (min δ₁ δ₂)
  have hε : 0 < ε := lt_min hδ (lt_min hδ₁ hδ₂)
  have cp := zero_lt_one.trans_le hC
  let r := ε/(2*C)
  have hr : 0 < r := by unfold r; positivity
  have er : C * (r+r) ≤ ε := by
    have eq := div_mul_cancel₀ ε (by positivity : 2*C ≠ 0)
    unfold r
    linarith only [eq]
  obtain ⟨n₄,nr⟩ := small_div (x := 1) hr
  obtain ⟨n₅,nd⟩ := small_div (x := M) hδ
  obtain ⟨n₆,hn₆⟩ := exists_nat_gt (d:ℝ)
  obtain ⟨b,hb,band⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (tree.and (small.and large))
  have size : (d:ℝ) ≤ (↑(n₁+n₂+n₃+n₄+n₅+n₆ : ℕ) : ℝ) :=
    hn₆.le.trans (Nat.cast_le.mpr (by omega))
  refine ⟨⟨hd,hl,hlu,hu,_,size,min b 1,lt_min hb one_pos,min_le_right _ _,M,hM,C,hC,
    r,hr,A.ρ,A.ρpos,A.ρlt,A.lo,A.hi,A.lopos,A.hipos,?_,inputs⟩⟩
  intro n hn q v hq hv L ld lv pq
  have np : 0 < n := by exact_mod_cast dp.trans_le (size.trans (Nat.cast_le.mpr hn))
  obtain ⟨R,hR⟩ := law_eq (d := d) dp pq hv.1 np
  rw [hR]
  obtain ⟨vt,vs,vl⟩ := band (show v ∈ Set.Ioc 0 b from ⟨hv.1,hv.2.trans (min_le_left _ _)⟩)
  have w := lv.trans_le (hv.2.trans (min_le_right _ _))
  obtain ⟨lo,hi,two,mom,second,-,-,approx,residual,rad⟩ :=
    vt n (by omega) q hq R L ld lv pq
  have mark : D.Mark R.P := ⟨(min_le_right _ _).trans lo,hi.trans md,two.trans md⟩
  refine ⟨second,mom,approx,residual,rad,⟨A.u R.P,A.w R.P,A.envelope mark⟩,?_⟩
  intro Q hQ close s hs J hj
  obtain ⟨b₄,s₄,u₄,-,ds,du⟩ := inputs L ld w R.P Q mom hQ s hs
  have near (S : FiniteLaw) (h : S.E (fun x => x^4) ≤ C)
      (t : disc (base L R.P) S ≤ ε) :
      D.Input S ∧ Large T m S ∧ disc (base L R.P) S ≤ δ := by
    obtain ⟨t₀,t₁,t₂⟩ := show disc (base L R.P) S ≤ δ ∧ disc (base L R.P) S ≤ δ₁ ∧
        disc (base L R.P) S ≤ δ₂ from by simpa [ε, le_min_iff] using t
    refine ⟨⟨?_,(lower_moment (by decide : 2 ≤ 4) h).trans cd,
      h.trans ((le_add_of_nonneg_left zero_le_one).trans cd),?_⟩,
      vl n (by omega) q hq R L ld lv S t₂,t₀⟩
    · change S.E (fun x => x) ≤ D.M
      simpa only [pow_one] using (lower_moment (by decide : 1 ≤ 4) h).trans cd
    · refine (S.mono fun x _ => Loss.ind_mono (fun h => le_trans h
        (show D.c ≤ c from min_le_left _ _))).trans ?_
      exact vs n (by omega) q hq R L ld lv S t₁
  have origin := (near _ b₄ ((disc_le fun _ _ => by simp [action]).trans hε.le)).1
  have ref : Center D q L R.P δ := ⟨ld,w,hq.1,hq.2.trans hu.le,mark,origin,
    residual.trans (nd n (by omega))⟩
  obtain ⟨i,ls,ts⟩ := near _ s₄ (ds.trans ((mul_le_mul_of_nonneg_left
    (add_le_add close (nr n (by omega))) cp.le).trans er))
  obtain ⟨j,lu,tu⟩ := near _ u₄ (du.trans ((mul_le_mul_of_nonneg_left
    (close.trans (le_add_of_nonneg_right hr.le)) cp.le).trans er))
  exact scalar_response A ⟨ref.low,ref.high,mark,i,j⟩ (ok ref i j ts tu) ls lu L.hd pq ld J hj

end SparseLaw.Slope
