import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.RCLike.TangentCone
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

open Filter Topology

set_option linter.unusedSectionVars false



-- Theorems which might be useful to add to Mathlib

-- Result when f is continuous on an open set containing a compact set
theorem ContDiffOn.exists_lipschitzOnWith' {E : Type u_4} {F : Type u_5}
    [E_nacg : NormedAddCommGroup E] [NormedSpace ℝ E]
    [F_nacg : NormedAddCommGroup F] [NormedSpace ℝ F]
    {s k : Set E} {f : E → F} {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f s) (hn : 1 ≤ n)
    (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s) :
    ∃ (K : NNReal), LipschitzOnWith K f k := by
      -- https://math.stackexchange.com/a/2338876
  by_contra h
  push Not at h

  -- Show f is bounded
  have hf' : ∀ x ∈ k, ContinuousAt f x := by
    intro x hx
    apply hf.continuousOn.continuousAt
    apply mem_nhds_iff.2
    use s
    simp [hs, Set.mem_of_mem_of_subset hx hks]
  obtain ⟨s', k_subset_s', s'_open, f_s'_bounded⟩ := Metric.exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hk hf'
  obtain ⟨M', hM'⟩ := Bornology.IsBounded.subset_closedBall f_s'_bounded 0
  let M := max M' 1
  have hM : f '' s' ⊆ Metric.closedBall 0 M := by
    apply subset_trans hM'
    apply Metric.closedBall_subset_closedBall
    simp [M]
  have M_pos : 0 < M := by simp [M]
  have f_bounded_by_M : ∀ x ∈ s', dist (f x) 0 ≤ M := by
    intro x hx
    apply Metric.mem_closedBall.1
    have f_x_mem_f_s' : f x ∈ f '' s' := by
      use x
    apply Set.mem_of_mem_of_subset f_x_mem_f_s' hM

  -- Show f is unbounded
  -- Nat has better coercions than Real, so we use n : Nat instead of n : Real
  let toSteepPairs := fun (n : ℕ) => {xy ∈ (Set.prod k k) | n * edist xy.1 xy.2 < edist (f xy.1) (f xy.2)}
  let Fs := Filter.generate {toSteepPairs n | n : ℕ}
  have kxk_isCompact := IsCompact.prod hk hk
  have Fs_le_P_kxk : Fs ≤ 𝓟 (Set.prod k k) := by
    intro t t_def
    simp [mem_principal] at t_def
    rewrite [mem_generate_iff]
    use {{xy ∈ (Set.prod k k) | f xy.1 ≠ f xy.2}}
    simp
    apply And.intro
    · use 0
      simp [toSteepPairs]
    · intro xy xy_def
      exact Set.mem_of_mem_of_subset xy_def.left t_def
  have Fs_neBot : Fs.NeBot := by
    simp [Fs, Filter.generate_neBot_iff]
    intro T T_def T_finite
    have Tmax_exists : ∃ n : ℕ, ∀ t ∈ T, toSteepPairs n ⊆ t := by
      apply T_finite.induction_on_subset (motive := fun s _ => ∃ n : ℕ, ∀ t ∈ s, toSteepPairs n ⊆ t)
      · use 0
        simp
      · have toSteepPairs_mono : ∀ m n, m ≤ n → toSteepPairs n ⊆ toSteepPairs m := by
          intro m n m_le_n
          simp [toSteepPairs]
          intro a b ab_mem_kxk h
          apply And.intro ab_mem_kxk
          calc ↑m * edist a b
            _ ≤ ↑n * edist a b := mul_le_mul_of_nonneg_right (Nat.cast_le.2 m_le_n) (by simp)
            _ < edist (f a) (f b) := h
        intro a s a_mem_T s_subset_T a_not_mem_s pre_exists_n
        obtain ⟨pre_n, pre_n_def⟩ := pre_exists_n
        obtain ⟨na, hna⟩ := Set.mem_of_mem_of_subset a_mem_T T_def
        use (max na pre_n)
        intro t t_def
        obtain t_eq_a | t_mem_s := t_def
        · have hmax : na ≤ max na pre_n := by apply le_max_left
          rewrite [t_eq_a, ←hna]
          apply toSteepPairs_mono na (max na pre_n) hmax
        · have hmax : pre_n ≤ max na pre_n := by apply le_max_right
          apply subset_trans (toSteepPairs_mono pre_n (max na pre_n) hmax) (pre_n_def t t_mem_s)
    obtain ⟨n, hn⟩ := Tmax_exists
    have toSteepPairs_n_nonempty : (toSteepPairs n).Nonempty := by
      specialize h n
      simp [LipschitzOnWith] at h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      use (x, y)
      simp [toSteepPairs]
      apply And.intro
      · simp [Set.prod, hx, hy]
      · --rewrite [dist_edist, dist_edist, ←ENNReal.toReal_ofReal (Nat.cast_nonneg n), ←ENNReal.toReal_mul, ENNReal.toReal_lt_toReal sorry sorry]
        simp [hxy]

    obtain ⟨xy, hxy⟩ := toSteepPairs_n_nonempty
    use xy.1, xy.2
    intro t ht
    apply Set.mem_of_mem_of_subset hxy (hn t ht)

  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := kxk_isCompact Fs_le_P_kxk
  simp at hx
  simp at hy
  let d := (dist x y) / 3
  by_cases d_pos : 0 < d
  · let Bxy := ((Metric.ball x d) ∩ s').prod ((Metric.ball y d) ∩ s')
    have Bxy_mem_nhds_xy : Bxy ∈ 𝓝 (x, y) := by
      rewrite [mem_nhds_iff]
      use Bxy
      apply And.intro (by rfl)
      apply And.intro
      · apply IsOpen.prod
        · apply IsOpen.inter Metric.isOpen_ball s'_open
        · apply IsOpen.inter Metric.isOpen_ball s'_open
      · simp only [Bxy]
        apply Set.mem_prod.2
        apply And.intro
        · apply And.intro
          · exact Metric.mem_ball_self d_pos
          · apply Set.mem_of_mem_of_subset hx k_subset_s'
        · apply And.intro
          · exact Metric.mem_ball_self d_pos
          · apply Set.mem_of_mem_of_subset hy k_subset_s'
    rewrite [clusterPt_iff_nonempty] at hxy
    let V := toSteepPairs (Nat.ceil (2 * M / d))
    have V_mem_Fs : V ∈ Fs := by
      apply Filter.mem_generate_of_mem
      use (Nat.ceil (2 * M / d))
    obtain ⟨⟨xi, yi⟩, xyi_mem_Bxy, xyi_mem_V⟩ := hxy Bxy_mem_nhds_xy V_mem_Fs
    have hdist_xi_yi : d < dist xi yi := by
      have dist_x_xi_lt_d : dist x xi < d := by
        rewrite [dist_comm]
        apply Metric.mem_ball.1 xyi_mem_Bxy.left.left
      have dist_x_xi_lt_d : dist yi y < d := Metric.mem_ball.1 xyi_mem_Bxy.right.left
      calc d
        _ = dist x y - d - d := by ring
        _ ≤ dist x xi + dist xi y - d - d := by linarith [dist_triangle x xi y]
        _ ≤ dist x xi - d + dist xi yi + dist yi y - d := by linarith [dist_triangle xi yi y]
        _ < dist xi yi := by linarith

    have hcontra : 2 * M < M + M := by
      have pairDist_pos : 0 < 2 * M / d := by
        apply div_pos (by linarith) d_pos
      have c_pos : 0 < ((Int.ceil (2 * M / d)) : ℝ) := by
        have h : 0 < Int.ceil (2 * M / d) := Int.ceil_pos.2 pairDist_pos
        exact Int.cast_pos.2 h
      have lhs_pos : 0 ≤ (Int.ceil (2 * M / d)) * dist xi yi := by
        linarith [mul_nonneg (b := dist xi yi) (le_of_lt c_pos) dist_nonneg]
      have h' : ↑(Nat.ceil (2 * M / d)) = ENNReal.ofReal (Int.ceil (2 * M / d)) := by
        simp [←Int.natCast_ceil_eq_ceil (le_of_lt pairDist_pos)]

      simp [V, toSteepPairs, edist_dist] at xyi_mem_V
      have h := xyi_mem_V.right
      rewrite [h',
        ←ENNReal.ofReal_mul (le_of_lt c_pos),
        ENNReal.ofReal_lt_iff_lt_toReal lhs_pos (by simp),
        ENNReal.toReal_ofReal dist_nonneg] at h

      calc 2 * M
        _ = 2 * M * (d * d⁻¹) := by
          rewrite [Field.mul_inv_cancel d (by linarith)]
          ring
        _ = 2 * M / d * d := by ring
        _ ≤ (Int.ceil (2 * M / d)) * d := mul_le_mul_of_nonneg_right (Int.le_ceil (2 * M / d)) (le_of_lt d_pos)
        _ ≤ (Int.ceil (2 * M / d)) * (dist xi yi) := by
          have h : 0 < (Int.ceil (2 * M / d)) := by
            rewrite [Int.ceil_pos]
            apply div_pos (by linarith) d_pos
          apply mul_le_mul_of_nonneg_left (le_of_lt hdist_xi_yi) (by linarith)
        _ < dist (f xi) (f yi) := h
        _ ≤ dist (f xi) 0 + dist 0 (f yi) := dist_triangle (f xi) 0 (f yi)
        _ = dist (f xi) 0 + dist (f yi) 0 := by simp [dist_comm]
        _ ≤ M + M := by
          have hMxi := f_bounded_by_M xi xyi_mem_Bxy.left.right
          have hMyi := f_bounded_by_M yi xyi_mem_Bxy.right.right
          linarith
    linarith only [hcontra]
  · have d_eq_zero : d = 0 := by
      have d_nonneg : 0 ≤ d := by
        simp only [d]
        linarith only [dist_nonneg (x := x) (y := y)]
      linarith
    have x_eq_y : x = y := by
      simpa [d, div_eq_zero_iff] using d_eq_zero
    rewrite [←x_eq_y] at hxy

    -- Show f is locally Lipschitz
    have f_differentiable := ContDiffOn.differentiableOn hf (ENat.one_le_iff_ne_zero_withTop.1 hn)
    have f'_cont := ContDiffOn.fderiv_of_isOpen hf hs (m := 0) hn
    -- Find a ball about x on which f' is bounded
    obtain ⟨f'_bdd_s, k_subset_f'_bdd_s, f'_bdd_s_open, f'_bornology_bdd⟩ :=
      Metric.exists_isOpen_isBounded_image_inter_of_isCompact_of_continuousOn hk hks f'_cont.continuousOn
    obtain ⟨f'_x'_bd, f'_x'_bdd⟩ := f'_bornology_bdd.exists_norm_le
    have f'_bdd_s_inter_s_open : IsOpen (f'_bdd_s ∩ s) :=
      IsOpen.inter f'_bdd_s_open hs
    have x_mem_f'_bdd_s_inter_s : x ∈ (f'_bdd_s ∩ s) := by
      apply (Set.mem_inter_iff x f'_bdd_s s).2
      apply And.intro
      · exact Set.mem_of_mem_of_subset hx k_subset_f'_bdd_s
      · exact Set.mem_of_mem_of_subset hx hks
    obtain ⟨f'_cont_r, f'_cont_r_pos, f'_cont_r_def⟩ := Metric.isOpen_iff.1 f'_bdd_s_inter_s_open x x_mem_f'_bdd_s_inter_s
    let f'_nhd_r := min f'_cont_r 1
    have f'_nhd_r_pos : 0 < f'_nhd_r := by simp [f'_nhd_r, f'_cont_r_pos]
    let f'_nhd := Metric.ball x f'_nhd_r
    have f'_nhd_mem_nhds_x : f'_nhd ∈ 𝓝 x := by
      apply Metric.mem_nhds_iff.2
      use f'_nhd_r
    have f'_nhd_subset_f'_bdd_s_inter_s : f'_nhd ⊆ (f'_bdd_s ∩ s) := by
      simp only [f'_nhd, f'_nhd_r]
      have ball_subset := Metric.ball_subset_ball (x := x) (min_le_left f'_cont_r 1)
      exact subset_trans ball_subset f'_cont_r_def
    have f'_nhd_subset_s : f'_nhd ⊆ s :=
      subset_trans f'_nhd_subset_f'_bdd_s_inter_s Set.inter_subset_right
    have f'_nhd_convex : Convex ℝ f'_nhd := convex_ball x f'_nhd_r
    let f'_nhd_bd := max f'_x'_bd 1
    have f'_nhd_bd_pos : 0 < f'_nhd_bd := by simp [f'_nhd_bd]
    have f'_nhd_bdd : ∀ x' ∈ f'_nhd, ‖fderiv ℝ f x'‖ ≤ f'_nhd_bd := by
      intro x' x'_mem_f'_nhd
      have x'_mem_f'_bdd_s_inter_s : x' ∈ (f'_bdd_s ∩ s) := by
        exact Set.mem_of_mem_of_subset x'_mem_f'_nhd f'_nhd_subset_f'_bdd_s_inter_s
      have f'_x'_mem_image : fderiv ℝ f x' ∈ fderiv ℝ f '' (f'_bdd_s ∩ s) :=
        Set.mem_image_of_mem (fderiv ℝ f) x'_mem_f'_bdd_s_inter_s
      specialize f'_x'_bdd (fderiv ℝ f x') f'_x'_mem_image
      simp [f'_nhd_bd, f'_x'_bdd]
    have f_diffble_on_nhd : ∀ x' ∈ f'_nhd, DifferentiableAt ℝ f x' := by
      intro x' x'_mem_f'_nhd
      apply f_differentiable.differentiableAt
      apply mem_nhds_iff.2
      use f'_nhd
      apply And.intro f'_nhd_subset_s
      apply And.intro
      · simp [f'_nhd, Metric.isOpen_ball]
      · exact x'_mem_f'_nhd
    have f_lip : ∀ xi xj, (hxi : xi ∈ f'_nhd) → (hxj : xj ∈ f'_nhd) → ‖f xj - f xi‖ ≤ f'_nhd_bd * ‖xj - xi‖ := by
      intro xi xj hxi hxj
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := f'_nhd) f_diffble_on_nhd f'_nhd_bdd f'_nhd_convex hxi hxj

    -- Find xi and xj which violate f being locally Lipschitz
    have Fs_eventually_far : Fs.Eventually (fun (xx : E × E) =>
        f'_nhd_bd.toNNReal * (edist xx.1 xx.2) < edist (f xx.1) (f xx.2)) := by
      rewrite [Filter.eventually_iff, Filter.mem_generate_iff]
      use { toSteepPairs (Nat.ceil f'_nhd_bd + 1) }
      apply And.intro (by simp)
      apply And.intro (by simp)
      simp [toSteepPairs]
      intro a b _ h
      by_cases hcases : edist a b = 0
      · rewrite [hcases, mul_zero] at h
        rewrite [hcases, mul_zero]
        exact h
      · have edist_a_b_finite : edist a b ≠ ⊤ := by
          by_contra edist_a_b_top
          simp [edist_a_b_top] at h
        have h' : ↑f'_nhd_bd.toNNReal < (↑⌈f'_nhd_bd⌉₊ + (1 : ENNReal)) := by
          calc ↑f'_nhd_bd.toNNReal
            _ ≤ ↑⌈f'_nhd_bd⌉₊ := by
              apply ENNReal.coe_le_coe.2
              apply Real.toNNReal_le_natCast.2
              apply Nat.le_ceil
            _ < (↑⌈f'_nhd_bd⌉₊ + (1 : ENNReal)) := by simp [ENNReal.lt_add_right]
        calc ↑f'_nhd_bd.toNNReal * edist a b
          _ < (↑⌈f'_nhd_bd⌉₊ + (1 : ENNReal)) * edist a b :=
            ENNReal.mul_lt_mul_left hcases edist_a_b_finite h'
          _ < edist (f a) (f b) := h
    have Fs_frequently_far := ClusterPt.frequently' hxy Fs_eventually_far
    have f'_nhd_x_f'_nhd_mem_nhds_xx : (f'_nhd.prod f'_nhd) ∈ 𝓝 (x, x) := by
      apply mem_nhds_prod_iff.2
      use f'_nhd, f'_nhd_mem_nhds_x, f'_nhd, f'_nhd_mem_nhds_x
      rfl
    obtain ⟨⟨xi, xj⟩, ⟨hxi, hxj⟩, hxixj⟩ := Filter.frequently_iff.1 Fs_frequently_far f'_nhd_x_f'_nhd_mem_nhds_xx
    have dist_fxi_fxj_pos : 0 < dist (f xi) (f xj) := by
      apply dist_pos.2
      apply edist_pos.1
      calc 0
        _ ≤ ↑f'_nhd_bd.toNNReal * edist xi xj := by simp
        _ < edist (f xi) (f xj) := hxixj
    have hcontra : dist (f xi) (f xj) < dist (f xi) (f xj) := by
      calc dist (f xi) (f xj)
        _ = ‖f xj - f xi‖ := by simp only [F_nacg.dist_eq, F_nacg.add_comm, F_nacg.sub_eq_add_neg]
        _ ≤ ↑f'_nhd_bd * ‖xj - xi‖ := f_lip xi xj hxi hxj
        _ = ↑f'_nhd_bd * (dist xi xj) := by simp only [sub_eq_add_neg, add_comm, E_nacg.dist_eq xi xj]
        _ < dist (f xi) (f xj) := by
          apply (ENNReal.ofReal_lt_ofReal_iff dist_fxi_fxj_pos).1
          rewrite [ENNReal.ofReal_mul (le_of_lt f'_nhd_bd_pos)]
          rewrite [←ENNReal.ofNNReal_toNNReal]
          simp [←edist_dist, hxixj]
    linarith only [hcontra]

-- Extends local Picard-Lindelof to interval (-ε, ∞)
-- Required additional hypotheses: K must be compact and invariant wrt all integral curves starting in K
structure PicardLindelofParams
    {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) where
  x₀ : E
  ε : ℝ
  ε_pos : 0 < ε
  a : NNReal
  r : NNReal
  L : NNReal
  K : NNReal
  r_pos : 0 < r
  h : ∀ (t₀ : ℝ), IsPicardLindelof (Function.const ℝ f) (tmin := t₀ - ε) (tmax := t₀ + ε) (by use t₀; simp [le_of_lt ε_pos]) x₀ a r L K

noncomputable def glued_sol
    {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s k : Set E} [(x : E) → Decidable (x ∈ k)] {f : E → E}
    (to_params : s → PicardLindelofParams f)
    (to_nhd : s → Set E)
    {xs : Set s} (xs_def : k ⊆ ⋃ i ∈ xs, to_nhd i)
    {ε : ℝ} (ε_pos : 0 < ε) (x₀ : E) (t : ℝ) :
    E := by
  if x₀_mem_k : x₀ ∈ k
  then
    if t_valid : -ε ≤ t
    then
      have x_exists : ∃ x ∈ xs, x₀ ∈ to_nhd x := by
        have x_subset_union_nhds := Set.mem_of_mem_of_subset x₀_mem_k xs_def
        rewrite [Set.mem_iUnion] at x_subset_union_nhds
        obtain ⟨x, x₀_mem_nhd_x⟩ := x_subset_union_nhds
        simp at x₀_mem_nhd_x
        use x
      let x := Classical.choose x_exists
      let x_picardLindelofParams := to_params x
      have local_sol_exists := IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith (x_picardLindelofParams.h 0)
      let local_sol := Classical.choose local_sol_exists

      if t ≤ ε
      then exact local_sol x₀ t
      else exact glued_sol to_params to_nhd xs_def ε_pos (local_sol x₀ ε) (t - ε)
    else exact x₀
  else exact x₀
termination_by Nat.floor (t / ε)
decreasing_by
  have ε_invertible : Invertible ε := by
    apply invertibleOfNonzero
    linarith
  rename_i t_large
  simp at t_large
  have t_div_ε_ge_1 : 1 < t / ε := by
    calc 1
      _ = ε / ε := by simp
      _ < t / ε := div_lt_div_of_pos_right t_large ε_pos
  ring_nf
  simp [←division_def, Nat.floor_pos, le_of_lt t_div_ε_ge_1]

theorem IsPicardLindelof.exists_hasDerivAt_lipschitzWith
    {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {s k : Set E} [(x : E) → Decidable (x ∈ k)] {f : E → E} (hf : ContDiffOn ℝ 1 f s) (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s)
      (hi : ∀ α : ℝ → E, α 0 ∈ k → IsIntegralCurveOn α (Function.const ℝ f) (Set.Ici 0) → ∀ t : ℝ, 0 ≤ t → α t ∈ k) :
    ∃ sol : E → ℝ → E, ∀ x ∈ k,
      sol x 0 = x
        ∧ (∃ nε < (0 : ℝ), IsIntegralCurveOn (sol x) (Function.const ℝ f) (Set.Ioi nε))
        ∧ ∃ L' : NNReal, ∀ t : ℝ, 0 ≤ t → LipschitzOnWith L' (fun (x : E) => sol x t) k := by
  let to_params : s → PicardLindelofParams f := fun (x₀ : s) => by
    have s_mem_nhds_x₀ : s ∈ 𝓝 (x₀ : E) := by
      simp [mem_nhds_iff]
      use s
      simp [hs]
    have h0 := IsPicardLindelof.of_contDiffAt_one (hf.contDiffAt s_mem_nhds_x₀)
    let ε := Classical.choose h0
    have h1 := Classical.choose_spec h0
    let ε_pos : 0 < ε := Classical.choose h1
    have h2 := Classical.choose_spec h1
    let a := Classical.choose h2
    have h3 := Classical.choose_spec h2
    let r := Classical.choose h3
    have h4 := Classical.choose_spec h3
    let L := Classical.choose h4
    have h5 := Classical.choose_spec h4
    let K := Classical.choose h5
    have h6 := Classical.choose_spec h5
    let r_pos := Classical.choose h6
    have h7 := Classical.choose_spec h6
    have h : ∀ (t₀ : ℝ), IsPicardLindelof (Function.const ℝ f) (tmin := t₀ - ε) (tmax := t₀ + ε) (by use t₀; simp [le_of_lt ε_pos]) x₀ a r L K := h7
    exact ⟨x₀, ε, ε_pos, a, r, L, K, r_pos, h⟩
  let to_nhd : s → Set E := fun (x₀ : s) => Metric.ball x₀ (to_params x₀).r
  have exists_finite_cover : ∃ (t : Finset s), k ⊆ ⋃ i ∈ t, to_nhd i := by
    apply IsCompact.elim_finite_subcover hk to_nhd
    · simp [to_nhd]
    · intro x x_mem_k
      have x_mem_s := Set.mem_of_mem_of_subset x_mem_k hks
      simp [to_nhd]
      use x, x_mem_s
      simp [(to_params ⟨x, x_mem_s⟩).r_pos]
  obtain ⟨xs, xs_def⟩ := exists_finite_cover

  -- Show that if xs is empty then the statement is trivially true
  by_cases xs_nonempty : xs = ∅
  · have k_empty : k = ∅ := by
      simp [xs_nonempty] at xs_def
      exact xs_def
    use fun (x : E) => Function.const ℝ x
    simp [k_empty]
  simp [←Finset.nonempty_iff_ne_empty] at xs_nonempty

  let ε := Finset.min' (xs.image (fun (x : s) => (to_params x).ε)) (by apply xs_nonempty.image)
  have ε_pos : 0 < ε := by
    simp [ε]
    intro ε' x' x'_mem_s x'_mem_xs ε'_def
    rewrite [←ε'_def]
    exact (to_params ⟨x', x'_mem_s⟩).ε_pos
  let sol := glued_sol to_params to_nhd xs_def ε_pos
  use sol

  intro x₀ x₀_mem_k

  have x_exists : ∃ x ∈ xs, x₀ ∈ to_nhd x := by
    have x_subset_union_nhds := Set.mem_of_mem_of_subset x₀_mem_k xs_def
    rewrite [Set.mem_iUnion] at x_subset_union_nhds
    obtain ⟨x, x₀_mem_nhd_x⟩ := x_subset_union_nhds
    simp at x₀_mem_nhd_x
    use x
  let x := Classical.choose x_exists
  have x_def := Classical.choose_spec x_exists
  let x_picardLindelofParams := to_params x
  let local_sol_exists := IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith (x_picardLindelofParams.h 0)
  let local_sol := Classical.choose local_sol_exists
  have local_sol_def := Classical.choose_spec local_sol_exists

  apply And.intro
  · dsimp [sol]
    simp (config := {singlePass := true}) only [glued_sol]
    simp [x₀_mem_k, le_of_lt ε_pos]
    have x₀_mem_ball : x₀ ∈ Metric.closedBall (x : E) x_picardLindelofParams.r :=
      Set.mem_of_mem_of_subset x_def.right Metric.ball_subset_closedBall
    exact (local_sol_def.left x₀ x₀_mem_ball).left
  apply And.intro
  · use -ε
    apply And.intro
    · simp [ε]
      intro ε' x' x'_mem_s x'_mem_xs ε'_def
      rewrite [←ε'_def]
      exact (to_params ⟨x', x'_mem_s⟩).ε_pos
    · sorry
  · -- k is compact, just use the fact that all the local_sol are continuous
    let L' := Finset.max' (xs.image (fun (x : s) => (to_params x).L)) (by apply xs_nonempty.image)
    use L'
    intro t t_nonneg
    intro x x_mem_k y y_mem_k
    simp (config := { singlePass := true }) [sol, glued_sol]
    have nε_le_t : -ε ≤ t := by sorry
    simp [x_mem_k, y_mem_k, nε_le_t]
    by_cases hn : Nat.floor (t / ε) = 0
    · have t_le_ε : t ≤ ε := by
        simp [div_lt_one ε_pos] at hn
        exact le_of_lt hn
      simp [t_le_ε]
      sorry
    · sorry


-- Two functions that are eventually equal must Tendsto atTop together
theorem tendsto_atTop_of_eventually_eq {X : Type u} [TopologicalSpace X]
    {α : Type u_1} [LinearOrder α] [Nonempty α]
    {l: Filter X} {f g : α → X}
    (h : EventuallyEq atTop f g) (h' : Filter.Tendsto f Filter.atTop l) :
    Filter.Tendsto g Filter.atTop l := by
  rewrite [EventuallyEq, eventually_atTop] at h
  obtain ⟨a, ha⟩ := h
  rewrite [tendsto_atTop'] at h'
  rewrite [tendsto_atTop']
  intro s s_mem_l
  obtain ⟨a', ha'⟩ := h' s s_mem_l
  use (max a a')
  intro b b_def
  simp at b_def
  specialize ha b b_def.left
  specialize ha' b b_def.right
  simp [←ha, ha']

-- Extends antitone Tendsto atTop results from globally antitone to eventually antitone
theorem tendsto_atTop_of_antitoneOn_Ici {ι : Type u_3} {α : Type u_4}
    [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace α] [ConditionallyCompleteLinearOrder α] [OrderTopology α]
    {f : ι → α} {i : ι} (h_mono : AntitoneOn f (Set.Ici i)) :
    Filter.Tendsto f Filter.atTop Filter.atBot ∨ ∃ (l : α), Filter.Tendsto f Filter.atTop (nhds l) := by
  let f' := fun (x : ι) => f (max x i)
  have f'_antitone : Antitone f' := by
    intro x y x_le_y
    simp [f']
    by_cases hx : x ≤ i
    · by_cases hy : y ≤ i
      · simp [hx, hy]
      · have y_ge_i := le_of_not_ge hy
        simp [hx, y_ge_i]
        apply h_mono
        · simp
        · simp [y_ge_i]
        · exact y_ge_i
    · have x_ge_i := le_of_not_ge hx
      have y_ge_i := le_trans x_ge_i x_le_y
      simp [x_ge_i, y_ge_i]
      apply h_mono x_ge_i y_ge_i x_le_y
  have f'_eventually_eq_f : EventuallyEq atTop f' f := by
    simp [EventuallyEq]
    use i
    intro x x_large
    simp [f', x_large]
  obtain f_to_inf | f_converges := tendsto_atTop_of_antitone f'_antitone
  · left
    apply tendsto_atTop_of_eventually_eq f'_eventually_eq_f f_to_inf
  · right
    obtain ⟨l, f_to_l⟩ := f_converges
    use l
    apply tendsto_atTop_of_eventually_eq f'_eventually_eq_f f_to_l

-- Tendsto atTop nhds says there exists a (unique) limit point,
-- so any MapClusterPt must be that point
theorem tendsto_atTop_unique_of_mapClusterPt {α : Type u_1} {β : Type u_2}
    [Nonempty α] [SemilatticeSup α] [TopologicalSpace β] [T2Space β]
    {f : α → β} {a b : β}
    (h : Filter.Tendsto f Filter.atTop (𝓝 a))
    (h' : MapClusterPt b Filter.atTop f) :
    a = b := by
  by_contra a_neq_b
  simp [tendsto_atTop_nhds] at h
  simp [mapClusterPt_iff_frequently, frequently_atTop, mem_nhds_iff] at h'
  obtain ⟨Ua, Ub, Ua_open, Ub_open, a_mem_Ua, b_mem_Ub, Ua_disjoint_Ub⟩ := t2_separation a_neq_b
  obtain ⟨N, N_def⟩ := h Ua a_mem_Ua Ua_open
  obtain ⟨n, n_large, f_n_mem_Ub⟩ := h' Ub Ub (by rfl) Ub_open b_mem_Ub N
  have f_n_mem_Ua := N_def n n_large
  let inter := Ua ∩ Ub
  simp [Disjoint] at Ua_disjoint_Ub
  have inter_empty := Ua_disjoint_Ub Set.inter_subset_left Set.inter_subset_right
  have f_n_mem_inter : f n ∈ Ua ∩ Ub := And.intro f_n_mem_Ua f_n_mem_Ub
  rewrite [inter_empty] at f_n_mem_inter
  contradiction



-- Proof of the generalized LaSalle's invariance theorem
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] --[TopologicalSpace U] [NonAssocSemiring U]

def is_invariant (A : Set U) (y : ℝ → U) :=
    ∀ t : ℝ, 0 ≤ t → y t ∈ A

variable {K : Set U} {F : U → U} [(x : U) → Decidable (x ∈ K)]

def is_sol (F : U → U) (K : Set U) (sol : U → ℝ → U) :=
    ∀ x ∈ K,
      sol x 0 = x
        ∧ (∃ nε < (0 : ℝ), IsIntegralCurveOn (sol x) (Function.const ℝ F) (Set.Ioi nε))
        ∧ ∃ L' : NNReal, ∀ t : ℝ, 0 ≤ t → LipschitzOnWith L' (fun (x : U) => sol x t) K

structure IsLaSalle (F : U → U) (K : Set U) where
  K_compact : IsCompact K
  K_invariant : ∀ y : ℝ → U, y 0 ∈ K → IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) → is_invariant K y
  F_lipschitz : ∃ L, LipschitzOnWith L F K
  sol_exists : ∃ sol : U → ℝ → U, is_sol F K sol

variable (isLaSalle : IsLaSalle F K)

theorem IsLaSalle.of_contDiffOn_open_superset {O : Set U}
    (K_compact : IsCompact K) (K_invariant : ∀ y : ℝ → U, y 0 ∈ K → IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) → is_invariant K y)
    (ho : IsOpen O) (hf : ContDiffOn ℝ 1 F O) (hk : K ⊆ O) :
    IsLaSalle F K := by
  obtain ⟨L, L_def⟩ := ContDiffOn.exists_lipschitzOnWith' hf (by trivial) ho K_compact hk
  have F_lipschitz : ∃ L, LipschitzOnWith L F K := by use L
  have sol_exists : ∃ sol : U → ℝ → U, is_sol F K sol :=
    IsPicardLindelof.exists_hasDerivAt_lipschitzWith hf ho K_compact hk K_invariant
  exact ⟨K_compact, K_invariant, F_lipschitz, sol_exists⟩

noncomputable def is_invariant_wrt_sols (A : Set U) :=
    ∀ y0 ∈ A, is_invariant A (Classical.choose isLaSalle.sol_exists y0)

lemma K_invariant_wrt_sols :
    is_invariant_wrt_sols isLaSalle K := by
  let sol := Classical.choose isLaSalle.sol_exists
  let sol_def := Classical.choose_spec isLaSalle.sol_exists
  intro y0 y0_def
  let y := sol y0
  obtain ⟨y_0_eq_y0, ⟨nε, nε_neg, y_integral_curve_on_Ioi⟩, _⟩ := sol_def y0 y0_def
  have y_integral_curve_on_Ici : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) :=
    IsIntegralCurveOn.mono y_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nε_neg)
  have y_0_mem_K : y 0 ∈ K := by
    rewrite [←y_0_eq_y0] at y0_def
    exact y0_def
  exact isLaSalle.K_invariant y y_0_mem_K y_integral_curve_on_Ici

def Γpos (y : ℝ → U) :=
    ⋂ ε > 0, ⋂ T > 0, {p : U | Set.Ioi T ∩ y ⁻¹' (Metric.ball p ε) ≠ ∅}

def cluster_at_infinity (y0 : U) : Set U :=
  {p : U | MapClusterPt p atTop (Classical.choose isLaSalle.sol_exists y0)}

lemma plim_set_cluster {y0 : U} :
    Γpos (Classical.choose isLaSalle.sol_exists y0) = cluster_at_infinity isLaSalle y0 := by
  obtain ⟨sol, sol_def⟩ := isLaSalle.sol_exists
  simp [Γpos, cluster_at_infinity]
  ext p
  simp [MapClusterPt, ClusterPt, inf_map_atTop_neBot_iff]
  apply Iff.intro
  · intro h Sp Sp_def T
    rewrite [Metric.mem_nhds_iff] at Sp_def
    obtain ⟨ε, ε_pos, ε_def⟩ := Sp_def
    have hε := h ε ε_pos
    have max_T_1_gt_0 : 0 < max T 1 := by
      calc 0 < (1 : ℝ) := by linarith
           _ ≤ (max T 1) := by apply le_max_right
    have hT := hε (max T 1) max_T_1_gt_0
    simp [←Set.nonempty_iff_ne_empty] at hT
    obtain ⟨t, t_large, t_def⟩ := hT
    use t
    apply And.intro
    · rewrite [Set.mem_Ioi] at t_large
      have max_T_1_ge_T : T ≤ max T 1 := by apply le_max_left
      linarith
    · exact Set.mem_of_mem_of_subset t_def ε_def
  · intro h ε ε_pos T T_pos
    obtain ⟨t, t_large, t_def⟩ := h (Metric.ball p ε) (Metric.ball_mem_nhds p ε_pos) (T + 1)
    simp [←Set.nonempty_iff_ne_empty]
    use t
    apply And.intro
    · rewrite [Set.mem_Ioi]
      linarith
    · exact t_def

def clusters_in (f : Filter U) (A : Set U) := ∃ p ∈ A, ClusterPt p f

def limS (A : Set U) : Set U :=
    ⋃ y0 ∈ A, cluster_at_infinity isLaSalle y0

lemma clusterpts_subset_of_compact_invariant (A : Set U) {y0 : U} (y0_def : y0 ∈ A) :
    (A ⊆ K) → (IsCompact A) → (is_invariant_wrt_sols isLaSalle A) →
    cluster_at_infinity isLaSalle y0 ⊆ A := by
  intro A_subset_K A_compact A_invariant p p_def
  rewrite [cluster_at_infinity, Set.mem_setOf] at p_def
  apply IsClosed.mem_of_mapClusterPt (IsCompact.isClosed A_compact) p_def
  rewrite [Filter.eventually_atTop]
  use 0
  exact A_invariant y0 y0_def

lemma limS_subset_K : limS isLaSalle K ⊆ K := by
  let sol := Classical.choose isLaSalle.sol_exists
  let sol_def := Classical.choose_spec isLaSalle.sol_exists
  intro p p_def
  rewrite [limS, Set.mem_iUnion₂] at p_def
  obtain ⟨y0, y0_def, y_def⟩ := p_def
  let y := sol y0
  obtain ⟨y_0_eq_y0, ⟨nε, nε_neg, y_integral_curve_on_Ioi⟩, _⟩ := sol_def y0 y0_def
  have y_integral_curve_on_Ici : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) :=
    IsIntegralCurveOn.mono y_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nε_neg)
  rewrite [←y_0_eq_y0] at y0_def
  rewrite [cluster_at_infinity, Set.mem_setOf] at y_def
  apply IsClosed.mem_of_mapClusterPt (IsCompact.isClosed isLaSalle.K_compact) y_def
  rewrite [Filter.eventually_atTop]
  use 0
  exact isLaSalle.K_invariant y y0_def y_integral_curve_on_Ici

lemma clusters_in_limS :
    ∀ y0 ∈ K, clusters_in (map (Classical.choose isLaSalle.sol_exists y0) atTop) (limS isLaSalle K) := by
  let sol := Classical.choose isLaSalle.sol_exists
  let sol_def := Classical.choose_spec isLaSalle.sol_exists
  intro y0 y0_def
  let y := sol y0
  have clusters_in_K : clusters_in (map y atTop) K := by
    apply IsCompact.exists_clusterPt isLaSalle.K_compact
    intro S S_def
    simp
    use 0
    intro t t_def
    have y_t_in_A : y t ∈ K := K_invariant_wrt_sols isLaSalle y0 y0_def t t_def
    exact Set.mem_of_mem_of_subset y_t_in_A S_def
  obtain ⟨p, p_def, p_clusterpt⟩ := clusters_in_K
  use p
  apply And.intro
  · simp [limS]
    use y0, y0_def
    rewrite [cluster_at_infinity]
    exact p_clusterpt
  · exact p_clusterpt

lemma clusters_to_limS : ∀ y0 ∈ K,
    cluster_at_infinity isLaSalle y0
        ⊆ limS isLaSalle K := by
  intro y0 y0_def p p_def
  simp [limS]
  use y0

include isLaSalle in
lemma integral_curve_continues (y yt₀ : ℝ → U) {t₀ : ℝ}
    (y0_mem_K : y 0 ∈ K) (t₀_nonneg : 0 ≤ t₀)
    (yt₀_def : yt₀ 0 = y t₀)
    (hy : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0))
    (hyt₀ : IsIntegralCurveOn yt₀ (Function.const ℝ F) (Set.Ici 0)) :
    ∀ t : ℝ, 0 ≤ t → yt₀ t = y (t₀ + t) := by
  intro t t_def
  let yt₀' := fun (t : ℝ) => y (t₀ + t)
  have hyt₀' : IsIntegralCurveOn yt₀' (Function.const ℝ F) (Set.Ici 0) := by
    intro t t_def
    simp at t_def
    by_cases h : 0 = t ∧ 0 = t₀
    · simp [yt₀']
      rewrite [←h.left, ←h.right]
      ring_nf
      exact hy 0 (Set.mem_Ici.2 (by linarith))
    · have t₀t_pos : 0 < t₀ + t := by
        rewrite [not_and_or] at h
        obtain t_nonzero | t₀_nonzero := h
        · linarith [lt_of_le_of_ne t_def t_nonzero]
        · linarith [lt_of_le_of_ne t₀_nonneg t₀_nonzero]
      have shift : yt₀' t = y (t₀ + t) := rfl
      simp
      have t₀t_mem_ici_0 : t₀ + t ∈ Set.Ici 0 := by
        simp
        linarith
      apply HasDerivAt.hasDerivWithinAt
      apply HasDerivAt.comp_const_add
      apply (hy (t₀ + t) t₀t_mem_ici_0).hasDerivAt
      rewrite [mem_nhds_iff]
      use Set.Ioo 0 (t₀ + t + 1)
      apply And.intro (subset_trans Set.Ioo_subset_Ioi_self Set.Ioi_subset_Ici_self)
      apply And.intro isOpen_Ioo
      rewrite [Set.mem_Ioo]
      exact And.intro (by linarith) (by linarith)
  have yt₀_eq_yt₀'_on : Set.EqOn yt₀ yt₀' (Set.Icc 0 t) := by
    obtain ⟨L', L'_def⟩ := isLaSalle.F_lipschitz
    have hv : ∀ t' ∈ Set.Ico 0 t, LipschitzOnWith L' ((Function.const ℝ F) t') ((Function.const ℝ K) t') := by
      intro t' t'_def
      simp [L'_def]
    have hf : ContinuousOn yt₀ (Set.Icc 0 t) := by
      intro t' t'_def
      apply HasDerivWithinAt.continuousWithinAt
      have hyt₀_on_ici := IsIntegralCurveOn.mono hyt₀ (Set.Icc_subset_Ici_self (a := t))
      exact hyt₀_on_ici t' t'_def
    have hf' : ∀ t' ∈ Set.Ico 0 t, HasDerivWithinAt yt₀ ((Function.const ℝ F) t' (yt₀ t')) (Set.Ici t') t' := by
      intro t' t'_def
      have hyt₀_on_ici := IsIntegralCurveOn.mono hyt₀ (Set.Ici_subset_Ici (a := t') (b := (0 : ℝ)).2 (Set.mem_Ico.1 t'_def).left)
      exact hyt₀_on_ici t' (Set.mem_Ici.2 (by rfl))
    have hfs : ∀ t' ∈ Set.Ico 0 t, yt₀ t' ∈ (Function.const ℝ K) t' := by
      intro t' t'_def
      refine isLaSalle.K_invariant yt₀ ?_ hyt₀ t' (Set.mem_Ico.1 t'_def).left
      rewrite [yt₀_def]
      exact isLaSalle.K_invariant y y0_mem_K hy t₀ t₀_nonneg
    have hg : ContinuousOn yt₀' (Set.Icc 0 t) := by
      intro t' t'_def
      apply HasDerivWithinAt.continuousWithinAt
      have hyt₀'_on_ici := IsIntegralCurveOn.mono hyt₀' (Set.Icc_subset_Ici_self (a := t))
      exact hyt₀'_on_ici t' t'_def
    have hg' : ∀ t' ∈ Set.Ico 0 t, HasDerivWithinAt yt₀' ((Function.const ℝ F) t' (yt₀' t')) (Set.Ici t') t' := by
      intro t' t'_def
      have hyt₀'_on_ici := IsIntegralCurveOn.mono hyt₀' (Set.Ici_subset_Ici (a := t') (b := (0 : ℝ)).2 (Set.mem_Ico.1 t'_def).left)
      exact hyt₀'_on_ici t' (Set.mem_Ici.2 (by rfl))
    have hgs : ∀ t' ∈ Set.Ico 0 t, yt₀' t' ∈ (Function.const ℝ K) t' := by
      intro t' t'_def
      refine isLaSalle.K_invariant yt₀' ?_ hyt₀' t' (Set.mem_Ico.1 t'_def).left
      simp [yt₀']
      exact isLaSalle.K_invariant y y0_mem_K hy t₀ t₀_nonneg
    have ha : yt₀ 0 = yt₀' 0 := by simp [yt₀', yt₀_def]
    exact ODE_solution_unique_of_mem_Icc_right hv hf hf' hfs hg hg' hgs ha
  have t_mem_icc : t ∈ Set.Icc 0 t := by trivial
  exact yt₀_eq_yt₀'_on t_mem_icc

include isLaSalle in
lemma invariant_pos_limit_set {y0 : U} (y0_def : y0 ∈ K) :
    is_invariant_wrt_sols isLaSalle
      (cluster_at_infinity isLaSalle y0) := by
  /-
    We need to show that for each point zt on z, y is frequently close to zt.

    General strategy:
    Get a small ball about z0. We will find a point yτ in this ball and travel for a length of
    time t along both y and z to get to the ball about zt. Since (sol _ t) is Lipschitz wrt
    initial point with constant L', the distance between the curves is bounded by L' times the
    size of the ball about z0. Hence if the ball about z0 is small enough, we can guarantee
    yτt is in the ball about zt.
  -/

  let sol := Classical.choose isLaSalle.sol_exists
  let sol_def := Classical.choose_spec isLaSalle.sol_exists
  intro z0 z0_def t t_nonneg
  let y := sol y0
  let z := sol z0

  -- Obtain a couple properties of sol
  obtain ⟨y_0_eq_y0, ⟨nε, nε_neg, y_integral_curve_on_Ioi⟩, _⟩ := sol_def y0 y0_def
  have y_integral_curve_on_Ici : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) :=
    IsIntegralCurveOn.mono y_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nε_neg)
  have y_0_mem_K : y 0 ∈ K := by
    rewrite [←y_0_eq_y0] at y0_def
    exact y0_def
  have z0_mem_K := Set.mem_of_mem_of_subset z0_def
      (clusterpts_subset_of_compact_invariant isLaSalle K y0_def (by rfl) isLaSalle.K_compact (K_invariant_wrt_sols isLaSalle))
  obtain ⟨_, _, L', L'_def⟩ := sol_def z0 z0_mem_K

  -- Get a ball about zt. We will need to show that y is frequently in this ball.
  rewrite [cluster_at_infinity, Set.mem_setOf, mapClusterPt_iff_frequently]
  intro Szt Szt_def
  obtain ⟨Nhd', Nhd'_def, Nhd'_open, zt_mem_Nhd'⟩ := mem_nhds_iff.1 Szt_def
  rewrite [Metric.isOpen_iff] at Nhd'_open
  obtain ⟨ε, ε_pos, ε_ball_subset⟩ := Nhd'_open (z t) zt_mem_Nhd'

  -- Get a small ball about z0
  let Sz0 := Metric.ball z0 (ε / (L' + 1))
  have Sz0_def : Sz0 ∈ 𝓝 z0 := by
    rewrite [mem_nhds_iff]
    use Sz0
    apply And.intro Set.Subset.rfl
    apply And.intro Metric.isOpen_ball
    apply Metric.mem_ball_self
    rewrite [div_pos_iff_of_pos_left ε_pos]
    calc (0 : ℝ)
      _ ≤ L' := NNReal.coe_nonneg L'
      _ < L' + 1 := by linarith
  rewrite [cluster_at_infinity, Set.mem_setOf, mapClusterPt_iff_frequently] at z0_def
  have Sz0_def := z0_def Sz0 Sz0_def

  -- Find τ such that yτ is in the ball about z0
  rewrite [frequently_atTop]
  intro T
  let T' := max T 0
  have T'_nonneg : 0 ≤ T' := le_max_right T 0
  obtain ⟨τ, τ_large, τ_def⟩ := frequently_atTop.1 Sz0_def T'
  have τ_nonneg : 0 ≤ τ := by linarith
  rewrite [Metric.mem_ball] at τ_def

  -- Travel along y and z
  use τ + t
  have τt_large : τ + t ≥ T := by
    calc τ + t
      _ ≥ T' + t := by rel [τ_large]
      _ ≥ T + t := by rel [le_max_left T 0]
      _ ≥ T := by linarith
  apply And.intro τt_large
  refine Set.mem_of_mem_of_subset ?_ Nhd'_def
  refine Set.mem_of_mem_of_subset ?_ ε_ball_subset
  let yτ := sol (y τ)
  have y_continues : y (τ + t) = yτ t := by
    obtain ⟨yτ_0_eq_y_τ, ⟨nετ, nετ_neg, yτ_integral_curve_on_Ioi⟩, _⟩ :=
      sol_def (y τ) (isLaSalle.K_invariant y y_0_mem_K y_integral_curve_on_Ici τ τ_nonneg)
    have yτ_integral_curve_on_Ici : IsIntegralCurveOn yτ (Function.const ℝ F) (Set.Ici 0) :=
      IsIntegralCurveOn.mono yτ_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nετ_neg)
    symm
    exact integral_curve_continues isLaSalle
      y yτ y_0_mem_K τ_nonneg yτ_0_eq_y_τ y_integral_curve_on_Ici yτ_integral_curve_on_Ici
      t t_nonneg
  simp [y, yτ, sol] at y_continues
  rewrite [Metric.mem_ball, y_continues]

  -- Bound the distance between yτt and zt
  specialize L'_def t t_nonneg
  rewrite [lipschitzOnWith_iff_dist_le_mul] at L'_def
  have y_τ_mem_K : y τ ∈ K := by
    exact isLaSalle.K_invariant y y_0_mem_K y_integral_curve_on_Ici τ τ_nonneg
  have y_τ_close := L'_def (y τ) y_τ_mem_K z0 z0_mem_K
  have L'_lt_add_one : 0 < L' + (1 : ℝ) := by
    calc (0 : ℝ)
      _ < 0 + 1 := by linarith
      _ ≤ ↑L' + (1 : ℝ) := by rel [NNReal.coe_nonneg L']
  have L'_ratio_lt_one : L' / (L' + (1 : ℝ)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  calc dist (yτ t) (z t)
    _ ≤ L' * dist (y τ) z0 := y_τ_close
    _ ≤ L' * (ε / (L' + 1)) := mul_le_mul_of_nonneg_left (le_of_lt τ_def) (NNReal.coe_nonneg L')
    _ = ε * (L' / (L' + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left L'_ratio_lt_one ε_pos
    _ = ε := by ring

lemma invariant_limS :
    is_invariant_wrt_sols isLaSalle (limS isLaSalle K) := by
  let sol := Classical.choose isLaSalle.sol_exists
  let sol_def := Classical.choose_spec isLaSalle.sol_exists
  intro y0 y0_def t t_nonneg
  rewrite [limS, Set.mem_iUnion₂] at y0_def
  obtain ⟨y0', y0'_def, y0_clusterpt⟩ := y0_def
  have y_t_clusterpt : sol y0 t ∈ cluster_at_infinity isLaSalle y0' :=
    invariant_pos_limit_set isLaSalle y0'_def y0 y0_clusterpt t t_nonneg
  have clusterpts_subset_limS : cluster_at_infinity isLaSalle y0' ⊆ limS isLaSalle K := by
    intro p p_def
    rewrite [cluster_at_infinity, Set.mem_setOf] at p_def
    rewrite [limS, Set.mem_iUnion₂]
    use y0', y0'_def
    exact p_def
  exact Set.mem_of_mem_of_subset y_t_clusterpt clusterpts_subset_limS

lemma stable_limS (V : U → ℝ) :
    (∀ p : U, p ∈ K → DifferentiableAt ℝ V p) →
    (∀ p : U, p ∈ K → ((fderiv ℝ V p) ∘ F) p ≤ 0) →
    limS isLaSalle K ⊆ {p ∈ K | ((fderiv ℝ V p) ∘ F) p = 0} := by
  let sol := Classical.choose isLaSalle.sol_exists
  let sol_def := Classical.choose_spec isLaSalle.sol_exists
  let V' := fderiv ℝ V
  intro V_differentiable tildeV_nonpos p p_def
  simp
  apply And.intro (Set.mem_of_mem_of_subset p_def (limS_subset_K isLaSalle))

  simp [limS] at p_def
  obtain ⟨y0, y0_mem_K, p_mem_cluster_y0⟩ := p_def
  have p_mem_K : p ∈ K := by
    apply Set.mem_of_mem_of_subset p_mem_cluster_y0
    exact subset_trans (clusters_to_limS isLaSalle y0 y0_mem_K) (limS_subset_K isLaSalle)

  -- Some properties of z will come from the fact that p is a cluster point of some solution y
  let y := sol y0
  obtain ⟨y_0_eq_y0, ⟨nε, nε_neg, y_integral_curve_on_Ioi_choose⟩, _⟩ := sol_def y0 y0_mem_K
  have y_integral_curve_on_Ioi : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ioi nε) := y_integral_curve_on_Ioi_choose
  have y_integral_curve_on_Ici : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) :=
    IsIntegralCurveOn.mono y_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nε_neg)
  have y_0_mem_K : y 0 ∈ K := by
    rewrite [←y_0_eq_y0] at y0_mem_K
    exact y0_mem_K
  have y_differentiable : ∀ t > 0, DifferentiableAt ℝ y t := by
    intro t t_pos
    apply DifferentiableWithinAt.differentiableAt
    · apply HasDerivWithinAt.differentiableWithinAt
      apply IsIntegralCurveOn.mono y_integral_curve_on_Ici Set.Ioi_subset_Ici_self
      exact t_pos
    · exact Ioi_mem_nhds t_pos
  have y_deriv : ∀ t ∈ Set.Ici 0, deriv y t = F (y t) := by
    intro t t_nonneg
    simp at t_nonneg
    have t_mem_Ioi_nε : nε < t := by linarith
    have t_mem_closure_Ioi_nε : t ∈ closure (Set.Ioi nε) := by
      simp
      linarith
    rewrite [←derivWithin_of_isOpen (isOpen_Ioi (a := nε)) t_mem_Ioi_nε]
    have uniqueDiffWithinAt_t :=
      uniqueDiffWithinAt_convex_of_isRCLikeNormedField (𝕜 := ℝ) (x := t) (convex_Ioi nε) (by simp) t_mem_closure_Ioi_nε
    simp [(y_integral_curve_on_Ioi t t_mem_Ioi_nε).derivWithin uniqueDiffWithinAt_t]

  let Vy := V ∘ y

  -- Vy is differentiable on its tail
  have V_differentiable_at_y : ∀ t ≥ 0, DifferentiableAt ℝ V (y t) := by
    intro t t_nonneg
    exact V_differentiable (y t) (isLaSalle.K_invariant y y_0_mem_K y_integral_curve_on_Ici t t_nonneg)
  have Vy_differentiable : ∀ t > 0, DifferentiableAt ℝ Vy t := by
    intro t t_pos
    have t_nonneg : 0 ≤ t := by linarith
    exact DifferentiableAt.comp t (V_differentiable_at_y t t_nonneg) (y_differentiable t t_pos)
  have Vy_deriv : ∀ t > 0, deriv Vy t = (V' (y t)) (F (y t)) := by
    intro t t_pos
    have t_nonneg : 0 ≤ t := by linarith
    have Vy_deriv := fderiv_comp_deriv t (V_differentiable_at_y t t_nonneg) (y_differentiable t t_pos)
    simp [Vy, V', Vy_deriv, y_deriv t t_nonneg]

  -- The tail of Vy is antitone, meaning it clusters
  have Vy_antitoneOn : AntitoneOn Vy (Set.Ici 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    · intro t t_ge_1
      simp at t_ge_1
      have t_pos : 0 < t := by linarith
      exact (Vy_differentiable t t_pos).continuousAt.continuousWithinAt
    · intro t t_gt_1
      simp at t_gt_1
      have t_pos : 0 < t := by linarith
      refine HasDerivWithinAt.mono ?_ interior_subset
      exact (Vy_differentiable t t_pos).hasDerivAt.hasDerivWithinAt
    · intro t t_gt_1
      simp at t_gt_1
      have t_pos : 0 < t := by linarith
      simp [Vy_deriv t t_pos]
      exact tildeV_nonpos (y t) (isLaSalle.K_invariant y y_0_mem_K y_integral_curve_on_Ici t (by linarith))
  have V_p_clusterpt_Vy : MapClusterPt (V p) atTop Vy :=
    MapClusterPt.continuousAt_comp (V_differentiable p p_mem_K).continuousAt p_mem_cluster_y0

  -- This cluster point must actually be a limit point
  have Vy_converges_to_V_p : Tendsto Vy atTop (𝓝 (V p)) := by
    have Vy_econverges : Tendsto Vy atTop atBot ∨ ∃ l : ℝ, Tendsto Vy atTop (𝓝 l) :=
      tendsto_atTop_of_antitoneOn_Ici Vy_antitoneOn
    obtain Vy_diverges_to_neg_inf | Vy_converges := Vy_econverges
    · simp [tendsto_atTop_atBot] at Vy_diverges_to_neg_inf
      simp [MapClusterPt, clusterPt_iff_frequently] at V_p_clusterpt_Vy
      obtain ⟨N, N_def⟩ := Vy_diverges_to_neg_inf ((V p) - 1)
      let B := Metric.ball (V p) 1
      have B_mem_nhds_V_p : B ∈ 𝓝 (V p) := by simp [B, Metric.ball_mem_nhds]
      specialize V_p_clusterpt_Vy B B_mem_nhds_V_p
      simp [frequently_atTop] at V_p_clusterpt_Vy
      obtain ⟨n, n_large, n_def⟩ := V_p_clusterpt_Vy N
      simp [B, Metric.mem_ball, dist] at n_def
      specialize N_def n n_large
      have h_contra : (1 : ℝ) < 1 := by
        calc 1
          _ = V p - (V p - 1) := by ring
          _ ≤ V p - Vy n := by linarith
          _ ≤ |V p - Vy n| := by apply le_abs_self
          _ = |Vy n - V p| := by apply abs_sub_comm
          _ < 1 := by apply n_def
      linarith
    · obtain ⟨l, Vy_converges_to_l⟩ := Vy_converges
      have l_eq_V_p : l = V p := tendsto_atTop_unique_of_mapClusterPt Vy_converges_to_l V_p_clusterpt_Vy
      rewrite [←l_eq_V_p]
      exact Vy_converges_to_l

  -- V is constantly V p on the set of cluster points of p
  let preim := V ⁻¹' {V p}
  have V_cluster_eq_V_p : cluster_at_infinity isLaSalle y0 ⊆ preim := by
    intro p' p'_def
    simp [preim]
    have V_p'_mapClusterPt : MapClusterPt (V p') atTop Vy := by
      apply MapClusterPt.continuousAt_comp
      have p'_mem_K : p' ∈ K := Set.mem_of_mem_of_subset p'_def
          (clusterpts_subset_of_compact_invariant isLaSalle K y0_mem_K (by rfl) isLaSalle.K_compact (K_invariant_wrt_sols isLaSalle))
      apply (V_differentiable p' p'_mem_K).continuousAt
      exact p'_def
    symm
    exact tendsto_atTop_unique_of_mapClusterPt Vy_converges_to_V_p V_p'_mapClusterPt

  let z := sol p
  obtain ⟨z_0_eq_p_choose, ⟨nε, nε_neg, z_integral_curve_on_Ioi_choose⟩, _⟩ := sol_def p p_mem_K
  have z_integral_curve_on_Ioi : IsIntegralCurveOn z (Function.const ℝ F) (Set.Ioi nε) := z_integral_curve_on_Ioi_choose
  have z_0_eq_p : z 0 = p := z_0_eq_p_choose
  have z_0_mem_K : z 0 ∈ K := by
    rewrite [←z_0_eq_p] at p_mem_K
    exact p_mem_K

  -- z is differentiable and has derivative F p
  have z_differentiable_at_0 : DifferentiableAt ℝ z 0 := by
    apply DifferentiableWithinAt.differentiableAt
    · exact (z_integral_curve_on_Ioi 0 (Set.mem_Ioi.2 nε_neg)).differentiableWithinAt
    · simp [mem_nhds_iff]
      use (Set.Ioi nε)
      simp [isOpen_Ioi, nε_neg]
  have z_deriv : deriv z 0 = F p := by
    rewrite [←derivWithin_of_isOpen (f := z) (x := (0 : ℝ)) (isOpen_Ioi (a := nε)) (by simp [nε_neg])]
    have uniqueDiffWithinAt_0 :=
      uniqueDiffWithinAt_convex_of_isRCLikeNormedField (𝕜 := ℝ) (x := 0) (convex_Ioi nε) (by simp) (by simp [le_of_lt, nε_neg])
    rewrite [(z_integral_curve_on_Ioi 0 (by simp [nε_neg])).derivWithin uniqueDiffWithinAt_0]
    simp [z_0_eq_p]

  let Vz := V ∘ z

  -- The derivative of Vz at 0 is exactly (V' p) (F p)
  have V_differentiable_at_z_0 := V_differentiable (z 0) z_0_mem_K
  have Vz_differentiable_at_0 : DifferentiableAt ℝ Vz 0 := by
    exact DifferentiableAt.comp 0 V_differentiable_at_z_0 z_differentiable_at_0
  have Vz_deriv : deriv Vz 0 = (V' p) (F p) := by
    have Vz_deriv := fderiv_comp (0 : ℝ) V_differentiable_at_z_0 z_differentiable_at_0
    rewrite [←fderiv_apply_one_eq_deriv]
    simp [Vz, V', Vz_deriv, z_0_eq_p, z_deriv]

  -- Vz is constant, therefore the derivative of Vz (at 0) is 0
  have Vz_const : ∀ t ∈ Set.Ici (0 : ℝ), Vz t = V p := by
    intro t t_nonneg
    have z_t_mem_cluster := invariant_pos_limit_set isLaSalle y0_mem_K p p_mem_cluster_y0 t t_nonneg
    have z_t_mem_preim : z t ∈ preim := by
      simp [z]
      exact Set.mem_of_mem_of_subset z_t_mem_cluster V_cluster_eq_V_p
    exact z_t_mem_preim
  have Vz_deriv_eq_0 : deriv Vz 0 = 0 := by
    have Vz_hasDerivAt := hasDerivAt_deriv_iff.2 Vz_differentiable_at_0
    simp [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff, eventually_nhds_iff] at Vz_hasDerivAt
    by_contra deriv_nonzero
    have c_pos : |deriv Vz 0| / 2 > 0 := by
      have abs_deriv_pos := abs_pos.2 deriv_nonzero
      linarith
    specialize Vz_hasDerivAt c_pos
    obtain ⟨S, S_def, S_open, zero_mem_S⟩ := Vz_hasDerivAt
    obtain ⟨ε, ε_pos, ε_def⟩ := Metric.isOpen_iff.1 S_open 0 zero_mem_S
    let δ := ε / 2
    have δ_pos : 0 < δ := by simp [δ, ε_pos]
    have δ_mem_Ici_0 : δ ∈ Set.Ici 0 := by simp [le_of_lt δ_pos]
    have δ_mem_S : δ ∈ S := by
      refine Set.mem_of_mem_of_subset ?_ ε_def
      simp [abs_of_pos δ_pos]
      simp [δ]
      exact ε_pos
    specialize S_def δ δ_mem_S
    simp [Vz_const δ δ_mem_Ici_0, Vz_const 0 Set.self_mem_Ici] at S_def
    rewrite [mul_comm] at S_def
    have h_contra := le_of_mul_le_mul_right S_def (abs_pos_of_pos δ_pos)
    linarith
  rewrite [←Vz_deriv_eq_0, Vz_deriv]
  simp [V']

theorem generalized_lasalle_invariance
    (V : U → ℝ) (V_diff : ∀ p : U, p ∈ K → DifferentiableAt ℝ V p)
    -- tildeV p = ((V' p) ∘ F) p
    (tildeV_leq_0 : ∀ p ∈ K, ((fderiv ℝ V p) ∘ F) p ≤ 0) :
    -- L ⊆ E
    (limS isLaSalle K ⊆ {p ∈ K | ((fderiv ℝ V p) ∘ F) p = 0})
    -- L is invariant
    ∧ (is_invariant_wrt_sols isLaSalle (limS isLaSalle K))
    -- y has cluster points in L
    ∧ (∀ y0 ∈ K, clusters_in (map (Classical.choose isLaSalle.sol_exists y0) atTop) (limS isLaSalle K))
    -- all cluster points of y are in L
    ∧ (∀ y0 ∈ K, cluster_at_infinity isLaSalle y0 ⊆ limS isLaSalle K) := by
  apply And.intro
  · exact stable_limS isLaSalle V V_diff tildeV_leq_0
  apply And.intro
  · exact invariant_limS isLaSalle
  apply And.intro
  · exact clusters_in_limS isLaSalle
  · exact clusters_to_limS isLaSalle
