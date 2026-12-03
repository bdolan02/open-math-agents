import OMAReductions.R_Erdos495_erdos_495_R1_H2_R1

-- Step Erdos495.erdos_495.R1.H2.R1.H1: hypothesis H1 of reduction Erdos495.erdos_495.R1.H2.R1
-- Credit: @bdolan02
-- Reduction Erdos495.erdos_495.R1.H2.R1 by @Oceanswave;
-- parent reduction Erdos495.erdos_495.R1 (providing `prod_nonneg` and `liminf_eq_zero_of`) by @rickmanelius.

theorem OMA.solution : OMA.R_Erdos495_erdos_495_R1_H2_R1.H1 := by
  intro hquant α β hbaα hbaβ hind htr
  apply OMA.R_Erdos495_erdos_495_R1.liminf_eq_zero_of
    (OMA.R_Erdos495_erdos_495_R1.prod_nonneg α β)
  intro ε hε N
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos one_pos hε) hm
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hmpos)
  obtain ⟨n, hn, hle⟩ := hquant α β hbaα hbaβ hind htr m N hm1
  refine ⟨n, hn, ?_⟩
  have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hle h1) hmpos.le
