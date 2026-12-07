import QECML

/-!
# Axioms of the main theorems

Run from the project root after `lake build`: `lake env lean scripts/Axioms.lean`. Each theorem should depend on
`propext`, `Classical.choice` and `Quot.sound` at most.
-/

-- the bound on the optimal failure probability and the threshold
#print axioms QECML.theoremB_a12_main
#print axioms QECML.threshold_a12_main
#print axioms QECML.theoremB_a12_2Dproved
#print axioms QECML.threshold_a12_2Dproved
#print axioms QECML.pMLPlanar_mono_q
#print axioms QECML.pMLPlanar_mono_size

-- the confidence statement
#print axioms QECML.theoremB_certified
#print axioms QECML.theoremB_certified_familywise
#print axioms QECML.cert_confidence_A
#print axioms QECML.cp_accept_A
#print axioms QECML.cp_reject_A

-- the accepted counts and the quoted Clopper–Pearson upper bounds
#print axioms QECML.obs_accept
#print axioms QECML.obsK_le
#print axioms QECML.obs_cp
#print axioms QECML.cp_upper_k3
#print axioms QECML.cp_upper_k6
#print axioms QECML.cp_upper_k8
#print axioms QECML.cp_upper_k9
#print axioms QECML.cp_tight_k3
#print axioms QECML.cp_tight_k6
#print axioms QECML.cp_tight_k8
#print axioms QECML.cp_tight_k9

-- the counts of the certificate under measurement errors
#print axioms QECML.d1_accept
#print axioms QECML.d1_rule_tail
#print axioms QECML.d1_cp
#print axioms QECML.d1_cp_upper_k4
#print axioms QECML.d1_cp_tight_k4

-- the threshold along subexponential (in particular polynomial) widths, and its confidence statement
#print axioms QECML.pMLPlanar_tendsto_zero_subexp
#print axioms QECML.pMLPlanar_exp_decay_subexp
#print axioms QECML.pMLPlanar_tendsto_zero_poly
#print axioms QECML.pMLPlanar_tendsto_zero_of_concl
#print axioms QECML.pMLPlanar_exp_decay_of_concl
#print axioms QECML.threshold_a12_general_certified
#print axioms QECML.threshold_a12_general_familywise
#print axioms QECML.subExp_of_le_poly
#print axioms QECML.subExp_of_log

-- the second certificate (p = 0.102, seven block types): the 2D lemma at its parameters, the block types, Theorem Q102,
-- the threshold along subexponential widths, and the confidence statements
#print axioms QECML.S3Fam.h2d_K2
#print axioms QECML.S3Fam.htype_of_hcovK
#print axioms QECML.theoremB_q102_main
#print axioms QECML.threshold_q102_main
#print axioms QECML.pMLPlanar_tendsto_zero_subexp_q102
#print axioms QECML.pMLPlanar_exp_decay_subexp_q102
#print axioms QECML.pMLPlanar_tendsto_zero_poly_q102
#print axioms QECML.pMLPlanar_tendsto_zero_of_conclQ102
#print axioms QECML.pMLPlanar_exp_decay_of_conclQ102
#print axioms QECML.theoremB_certified_q102
#print axioms QECML.threshold_certified_q102
#print axioms QECML.threshold_q102_general_certified
#print axioms QECML.theoremB_certified_q102_familywise
#print axioms QECML.threshold_q102_general_familywise
#print axioms QECML.cp_accept_q102
#print axioms QECML.cp_reject_q102
#print axioms QECML.cert_confidence_q102

-- the accepted counts of the second certificate and the quoted Clopper–Pearson upper bounds
#print axioms QECML.obs_accept_q102
#print axioms QECML.obsKQ102_le
#print axioms QECML.obs_cp_q102
#print axioms QECML.cp_upper_q102_k3
#print axioms QECML.cp_upper_q102_k6
#print axioms QECML.cp_upper_q102_k8
#print axioms QECML.cp_upper_q102_k11
#print axioms QECML.cp_upper_q102_k12
#print axioms QECML.cp_upper_q102_k13
#print axioms QECML.cp_tight_q102_k3
#print axioms QECML.cp_tight_q102_k6
#print axioms QECML.cp_tight_q102_k8
#print axioms QECML.cp_tight_q102_k11
#print axioms QECML.cp_tight_q102_k12
#print axioms QECML.cp_tight_q102_k13

-- the q = 0.103 certificate (seven block types, eps* = 3.29e-4): the 2D lemma at its parameters, Theorem Q103, the
-- threshold along subexponential widths, the confidence statements of the sequential design, the registered looks
#print axioms QECML.S3Fam.h2d_E329
#print axioms QECML.S3Fam.theoremB_E329
#print axioms QECML.S3Fam.threshold_E329
#print axioms QECML.theoremB_q103_main
#print axioms QECML.threshold_q103_main
#print axioms QECML.pMLPlanar_tendsto_zero_subexp_q103
#print axioms QECML.pMLPlanar_exp_decay_subexp_q103
#print axioms QECML.pMLPlanar_tendsto_zero_poly_q103
#print axioms QECML.pMLPlanar_tendsto_zero_of_conclQ103
#print axioms QECML.pMLPlanar_exp_decay_of_conclQ103
#print axioms QECML.cert_confidence_seq_iut
#print axioms QECML.cert_confidence_seq_iut_unif
#print axioms QECML.S3Fam.certified_seqK_iut
#print axioms QECML.theoremB_certified_q103_seq
#print axioms QECML.threshold_q103_general_certified_seq
#print axioms QECML.theoremB_certified_q103
#print axioms QECML.threshold_q103_certified
#print axioms QECML.cp_q103
#print axioms QECML.cp_accept_q103_j1
#print axioms QECML.cp_accept_q103_j2
#print axioms QECML.cp_accept_q103_j3
#print axioms QECML.cp_reject_q103_j1
#print axioms QECML.cp_reject_q103_j2
#print axioms QECML.cp_reject_q103_j3

-- the accepted counts of the q = 0.103 certificate, the certified statements instantiated with them, and the quoted
-- Clopper–Pearson upper bounds
#print axioms QECML.obs_accept_q103
#print axioms QECML.obs_first_q103
#print axioms QECML.obs_cp_q103
#print axioms QECML.obs_in_accept_q103
#print axioms QECML.theoremB_certified_q103_obs
#print axioms QECML.threshold_q103_certified_obs
#print axioms QECML.cp_upper_q103_bulk
#print axioms QECML.cp_upper_q103_L0
#print axioms QECML.cp_upper_q103_L1_R0
#print axioms QECML.cp_upper_q103_L2
#print axioms QECML.cp_upper_q103_R1
#print axioms QECML.cp_upper_q103_R2
#print axioms QECML.cp_tight_q103_bulk
#print axioms QECML.cp_tight_q103_L0
#print axioms QECML.cp_tight_q103_L1_R0
#print axioms QECML.cp_tight_q103_L2
#print axioms QECML.cp_tight_q103_R1
#print axioms QECML.cp_tight_q103_R2

-- the bound and the threshold with per-type levels at q = 0.104, and the bound along subexponential widths
#print axioms QECML.S3Fam.theoremB_T354
#print axioms QECML.S3Fam.threshold_T354
#print axioms QECML.theoremB_q104_T354
#print axioms QECML.threshold_q104_T354
#print axioms QECML.S3Fam.theoremB_of_hypsKCol
#print axioms QECML.theoremB_q104_TE
#print axioms QECML.threshold_q104_TE
#print axioms QECML.pMLPlanar_tendsto_zero_of_conclQ104TE
#print axioms QECML.pMLPlanar_exp_decay_of_conclQ104TE
#print axioms QECML.pMLPlanar_tendsto_zero_subexp_q104_TE
#print axioms QECML.pMLPlanar_exp_decay_subexp_q104_TE
#print axioms QECML.pMLPlanar_tendsto_zero_poly_q104_TE
#print axioms QECML.thresholdConclQ104TE_of_theoremQ104TEConcl
#print axioms QECML.threshold_q104_TE_general_certified_seq
#print axioms QECML.cert_confidence_seq_iut_typed
#print axioms QECML.S3Fam.certified_seqKCol_iut
#print axioms QECML.theoremB_certified_q104_TE_seq

-- the q = 0.104 certificate: the registered looks, the certified statements and the accepted counts
#print axioms QECML.cp_accept_q104_bulk_j1
#print axioms QECML.cp_reject_q104_bulk_j1
#print axioms QECML.cp_accept_q104_bulk_j2
#print axioms QECML.cp_reject_q104_bulk_j2
#print axioms QECML.cp_accept_q104_bulk_j3
#print axioms QECML.cp_reject_q104_bulk_j3
#print axioms QECML.cp_accept_q104_edge_j1
#print axioms QECML.cp_reject_q104_edge_j1
#print axioms QECML.cp_accept_q104_edge_j2
#print axioms QECML.cp_reject_q104_edge_j2
#print axioms QECML.cp_accept_q104_edge_j3
#print axioms QECML.cp_reject_q104_edge_j3
#print axioms QECML.cpU_q104_bulk_j1
#print axioms QECML.cpU_q104_bulk_j2
#print axioms QECML.cpU_q104_bulk_j3
#print axioms QECML.union_q104_bulk
#print axioms QECML.cpU_q104_edge_j1
#print axioms QECML.cpU_q104_edge_j2
#print axioms QECML.cpU_q104_edge_j3
#print axioms QECML.union_q104_edge
#print axioms QECML.chat_L0_L1_R0
#print axioms QECML.chat_L2
#print axioms QECML.chat_bulk
#print axioms QECML.chat_R2
#print axioms QECML.chat_R1
#print axioms QECML.chat_bulk_formA
#print axioms QECML.chat_L2_formA
#print axioms QECML.chat_least_formA
#print axioms QECML.cert_confidence_seq_iut_typedN
#print axioms QECML.S3Fam.certified_seqKCol_iutN
#print axioms QECML.theoremB_certified_q104_TE_seqN
#print axioms QECML.threshold_q104_TE_general_certified_seqN
#print axioms QECML.cert_confidence_seq_iut_union
#print axioms QECML.S3Fam.certified_seqKCol_iut_union
#print axioms QECML.theoremB_certified_q104_TE_useq
#print axioms QECML.threshold_q104_TE_general_certified_useq
#print axioms QECML.cuts_lt_looksQ104
#print axioms QECML.edge_level_q104
#print axioms QECML.levelKCol_q104_nonneg
#print axioms QECML.levelKCol_q104_le_one
#print axioms QECML.cp_q104
#print axioms QECML.union_q104
#print axioms QECML.theoremB_certified_q104_TE
#print axioms QECML.threshold_q104_TE_certified
#print axioms QECML.theoremB_certified_q104_TE_perlook
#print axioms QECML.threshold_q104_TE_certified_perlook
#print axioms QECML.obs_accept_q104
#print axioms QECML.obs_first_q104
#print axioms QECML.obs_cp_q104
#print axioms QECML.obs_in_accept_q104
#print axioms QECML.theoremB_certified_q104_TE_obs
#print axioms QECML.threshold_q104_TE_certified_obs
#print axioms QECML.cp_upper_q104_L0_L1_R0
#print axioms QECML.cp_tight_q104_L0_L1_R0
#print axioms QECML.cp_upper_q104_L2
#print axioms QECML.cp_tight_q104_L2
#print axioms QECML.cp_upper_q104_bulk
#print axioms QECML.cp_tight_q104_bulk
#print axioms QECML.cp_upper_q104_R2
#print axioms QECML.cp_tight_q104_R2
#print axioms QECML.cp_upper_q104_R1
#print axioms QECML.cp_tight_q104_R1

-- the stacked T2* bound and the threshold at q = 0.105 (edge columns at 4.8 times the bulk level), and along widths
#print axioms QECML.S3Fam.HstatKCol_mono_kappa
#print axioms QECML.theoremB_q105_M3c
#print axioms QECML.threshold_q105_M3c
#print axioms QECML.theoremB_q105_ST
#print axioms QECML.threshold_q105_ST
#print axioms QECML.S3Fam.h2dCol_ST
#print axioms QECML.theoremB_q105_STh
#print axioms QECML.threshold_q105_STh
#print axioms QECML.pMLPlanar_tendsto_zero_of_conclQ105M3c
#print axioms QECML.pMLPlanar_exp_decay_of_conclQ105M3c
#print axioms QECML.pMLPlanar_tendsto_zero_subexp_q105_M3c
#print axioms QECML.pMLPlanar_exp_decay_subexp_q105_M3c
#print axioms QECML.pMLPlanar_tendsto_zero_poly_q105_M3c
#print axioms QECML.thresholdWidthConclQ105M3c_of_theoremQ105M3cConcl
#print axioms QECML.threshold_q105_M3c_width_general_certified_useq
#print axioms QECML.threshold_q105_M3c_width_certified
#print axioms QECML.threshold_q105_M3c_width_certified_obs

-- the q = 0.105 certificate: the registered looks, the certified statements, the accepted counts and the eps_hat checks
#print axioms QECML.cpU_q105_bulk_j1
#print axioms QECML.cpA_q105_bulk_j1
#print axioms QECML.cpU_q105_bulk_j2
#print axioms QECML.cpA_q105_bulk_j2
#print axioms QECML.cpU_q105_bulk_j3
#print axioms QECML.cpA_q105_bulk_j3
#print axioms QECML.union_q105_bulk
#print axioms QECML.cpU_q105_edge_j1
#print axioms QECML.cpA_q105_edge_j1
#print axioms QECML.cpU_q105_edge_j2
#print axioms QECML.cpA_q105_edge_j2
#print axioms QECML.cpU_q105_edge_j3
#print axioms QECML.cpA_q105_edge_j3
#print axioms QECML.union_q105_edge
#print axioms QECML.cert_confidence_seq_iut_union_act
#print axioms QECML.S3Fam.certified_seqKCol_iut_union_act
#print axioms QECML.theoremB_certified_q105_M3c_useq
#print axioms QECML.threshold_q105_M3c_certified_useq
#print axioms QECML.cuts_lt_looksQ105
#print axioms QECML.edge_level_q105
#print axioms QECML.union_q105
#print axioms QECML.theoremB_certified_q105_M3c
#print axioms QECML.threshold_q105_M3c_certified
#print axioms QECML.chat_q105_bulk
#print axioms QECML.chat_q105_L0_L2_R0
#print axioms QECML.chat_q105_L1
#print axioms QECML.chat_q105_R1_R2
#print axioms QECML.chat_q105_bulk_formA
#print axioms QECML.chat_q105_L0_L2_R0_formA
#print axioms QECML.chat_q105_L1_formA
#print axioms QECML.chat_q105_R1_R2_formA
#print axioms QECML.chat_q105_least_formA
#print axioms QECML.obs_act_q105
#print axioms QECML.obs_accept_q105
#print axioms QECML.obs_first_q105
#print axioms QECML.obs_cp_q105
#print axioms QECML.obs_in_accept_q105
#print axioms QECML.theoremB_certified_q105_M3c_obs
#print axioms QECML.threshold_q105_M3c_certified_obs
#print axioms QECML.cp_upper_q105_bulk
#print axioms QECML.cp_tight_q105_bulk
#print axioms QECML.cp_upper_q105_L0_L2_R0
#print axioms QECML.cp_tight_q105_L0_L2_R0
#print axioms QECML.cp_upper_q105_L1
#print axioms QECML.cp_tight_q105_L1
#print axioms QECML.cp_upper_q105_R1_R2
#print axioms QECML.cp_tight_q105_R1_R2
