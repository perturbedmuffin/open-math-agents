import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @perturbedmuffin
-- The merged reduction file proves this hypothesis itself (declaration two_power_bound), so the step is closed by it.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.two_power_bound
