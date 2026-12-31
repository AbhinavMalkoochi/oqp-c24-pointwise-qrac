import FrontierB

/-! Per-proof checks and the full project dependency graph. -/
open Lean Elab Command
set_option format.width 240

#print axioms C24.FrontierB.Band.Code.blend
#print axioms C24.FrontierB.Band.Code.density
#print axioms C24.FrontierB.Band.Code.interval
#print axioms C24.FrontierB.Band.Code.mono
#print axioms C24.FrontierB.Band.Code.refute
#print axioms C24.FrontierB.Band.Code.toSep
#print axioms C24.FrontierB.Band.cap_of_dual
#print axioms C24.FrontierB.Band.complete
#print axioms C24.FrontierB.Band.edge
#print axioms C24.FrontierB.Band.ev_bit
#print axioms C24.FrontierB.Band.ev_line
#print axioms C24.FrontierB.Band.glue_mix
#print axioms C24.FrontierB.Band.line_psd
#print axioms C24.FrontierB.Band.line_trace
#print axioms C24.FrontierB.Band.score_glue
#print axioms C24.FrontierB.Band.trace_real
#print axioms C24.FrontierB.Blind.Hidden.append
#print axioms C24.FrontierB.Blind.Hidden.hits_eq
#print axioms C24.FrontierB.Blind.Hidden.hits_pos
#print axioms C24.FrontierB.Blind.Hidden.relabel
#print axioms C24.FrontierB.Blind.Hidden.strip
#print axioms C24.FrontierB.Blind.Hides.diag
#print axioms C24.FrontierB.Blind.Inv.sgn_mul
#print axioms C24.FrontierB.Blind.Masks28.chi_fn
#print axioms C24.FrontierB.Blind.Masks28.code_lt
#print axioms C24.FrontierB.Blind.Masks28.cost_total
#print axioms C24.FrontierB.Blind.Masks28.fn_surj
#print axioms C24.FrontierB.Blind.Masks28.full
#print axioms C24.FrontierB.Blind.Masks28.full_bits
#print axioms C24.FrontierB.Blind.Masks28.isolated_diag
#print axioms C24.FrontierB.Blind.Masks28.loops_le
#print axioms C24.FrontierB.Blind.Masks28.mask_ne
#print axioms C24.FrontierB.Blind.Masks28.meets
#print axioms C24.FrontierB.Blind.Masks28.mem_code
#print axioms C24.FrontierB.Blind.Masks28.mixed_value
#print axioms C24.FrontierB.Blind.Masks28.pairs_le
#print axioms C24.FrontierB.Blind.Masks28.pure_value
#print axioms C24.FrontierB.Blind.Masks28.root17
#print axioms C24.FrontierB.Blind.Masks28.row_fn
#print axioms C24.FrontierB.Blind.Masks28.rows_bit
#print axioms C24.FrontierB.Blind.Masks28.rows_lt
#print axioms C24.FrontierB.Blind.Masks28.sep_active
#print axioms C24.FrontierB.Blind.Masks28.sep_sum
#print axioms C24.FrontierB.Blind.Masks28.single_pow
#print axioms C24.FrontierB.Blind.Masks28.size
#print axioms C24.FrontierB.Blind.Masks28.slot_cost
#print axioms C24.FrontierB.Blind.Masks28.through
#print axioms C24.FrontierB.Blind.Masks28.uniq_syndromes
#print axioms C24.FrontierB.Blind.Plan.card_reg
#print axioms C24.FrontierB.Blind.Plan.coherent_score
#print axioms C24.FrontierB.Blind.Plan.coherent_sep
#print axioms C24.FrontierB.Blind.Plan.coherent_state
#print axioms C24.FrontierB.Blind.Plan.coherent_total
#print axioms C24.FrontierB.Blind.Plan.cols_avg
#print axioms C24.FrontierB.Blind.Plan.cols_block
#print axioms C24.FrontierB.Blind.Plan.cols_iso
#print axioms C24.FrontierB.Blind.Plan.glow_flip
#print axioms C24.FrontierB.Blind.Plan.hard_density
#print axioms C24.FrontierB.Blind.Plan.hard_sep
#print axioms C24.FrontierB.Blind.Plan.hard_total
#print axioms C24.FrontierB.Blind.Plan.loc_mask
#print axioms C24.FrontierB.Blind.Plan.loc_ne
#print axioms C24.FrontierB.Blind.Plan.loc_update
#print axioms C24.FrontierB.Blind.Plan.met_gain
#print axioms C24.FrontierB.Blind.Plan.met_hides
#print axioms C24.FrontierB.Blind.Plan.meter_povm
#print axioms C24.FrontierB.Blind.Plan.pairPure_sum
#print axioms C24.FrontierB.Blind.Plan.pair_total
#print axioms C24.FrontierB.Blind.Plan.pick
#print axioms C24.FrontierB.Blind.Plan.refute_mixed
#print axioms C24.FrontierB.Blind.Plan.refute_pure
#print axioms C24.FrontierB.Blind.Plan.reg_avg
#print axioms C24.FrontierB.Blind.Plan.reg_block
#print axioms C24.FrontierB.Blind.Plan.reg_const
#print axioms C24.FrontierB.Blind.Plan.reg_flip
#print axioms C24.FrontierB.Blind.Plan.reg_gram
#print axioms C24.FrontierB.Blind.axes_exist
#print axioms C24.FrontierB.Blind.axis_sq
#print axioms C24.FrontierB.Blind.chi_or
#print axioms C24.FrontierB.Blind.chi_syn
#print axioms C24.FrontierB.Blind.coef_empty
#print axioms C24.FrontierB.Blind.coef_sq
#print axioms C24.FrontierB.Blind.cube_code
#print axioms C24.FrontierB.Blind.dim_sum
#print axioms C24.FrontierB.Blind.dock_iso
#print axioms C24.FrontierB.Blind.dock_lift
#print axioms C24.FrontierB.Blind.far_lower
#print axioms C24.FrontierB.Blind.far_nonneg
#print axioms C24.FrontierB.Blind.far_sq
#print axioms C24.FrontierB.Blind.far_upper
#print axioms C24.FrontierB.Blind.four_comm
#print axioms C24.FrontierB.Blind.gain_abs
#print axioms C24.FrontierB.Blind.gain_add
#print axioms C24.FrontierB.Blind.gain_expand
#print axioms C24.FrontierB.Blind.gain_kron_sum
#print axioms C24.FrontierB.Blind.gain_lift
#print axioms C24.FrontierB.Blind.gain_neg
#print axioms C24.FrontierB.Blind.gain_pull
#print axioms C24.FrontierB.Blind.gain_smul
#print axioms C24.FrontierB.Blind.gain_sum
#print axioms C24.FrontierB.Blind.gain_swap
#print axioms C24.FrontierB.Blind.gain_symmetrize
#print axioms C24.FrontierB.Blind.gain_zero
#print axioms C24.FrontierB.Blind.glow_axis
#print axioms C24.FrontierB.Blind.glow_bloch
#print axioms C24.FrontierB.Blind.glow_psd
#print axioms C24.FrontierB.Blind.glow_trace
#print axioms C24.FrontierB.Blind.half_axis
#print axioms C24.FrontierB.Blind.half_frame
#print axioms C24.FrontierB.Blind.hidden_cube
#print axioms C24.FrontierB.Blind.hidden_seeds
#print axioms C24.FrontierB.Blind.isolated_le
#print axioms C24.FrontierB.Blind.kill
#print axioms C24.FrontierB.Blind.kron_clifford
#print axioms C24.FrontierB.Blind.kron_iso
#print axioms C24.FrontierB.Blind.loops_sum
#print axioms C24.FrontierB.Blind.moment_any
#print axioms C24.FrontierB.Blind.mul_swap
#print axioms C24.FrontierB.Blind.near_lower
#print axioms C24.FrontierB.Blind.near_nonneg
#print axioms C24.FrontierB.Blind.near_sq
#print axioms C24.FrontierB.Blind.near_upper
#print axioms C24.FrontierB.Blind.on_flip
#print axioms C24.FrontierB.Blind.orth
#print axioms C24.FrontierB.Blind.pair_signal
#print axioms C24.FrontierB.Blind.phase_average
#print axioms C24.FrontierB.Blind.phase_sum
#print axioms C24.FrontierB.Blind.phase_unit
#print axioms C24.FrontierB.Blind.plain_bound
#print axioms C24.FrontierB.Blind.prefix_povm
#print axioms C24.FrontierB.Blind.prefix_score
#print axioms C24.FrontierB.Blind.prod_or
#print axioms C24.FrontierB.Blind.pull_pull
#print axioms C24.FrontierB.Blind.pull_total
#print axioms C24.FrontierB.Blind.resample
#print axioms C24.FrontierB.Blind.rest_split
#print axioms C24.FrontierB.Blind.rest_update
#print axioms C24.FrontierB.Blind.score_gain
#print axioms C24.FrontierB.Blind.score_lift_two
#print axioms C24.FrontierB.Blind.seen_sq
#print axioms C24.FrontierB.Blind.sgn_inj
#print axioms C24.FrontierB.Blind.sgn_syn
#print axioms C24.FrontierB.Blind.shuffle
#print axioms C24.FrontierB.Blind.sign_or
#print axioms C24.FrontierB.Blind.signal_diag
#print axioms C24.FrontierB.Blind.signal_eq
#print axioms C24.FrontierB.Blind.signal_le
#print axioms C24.FrontierB.Blind.slot_diag
#print axioms C24.FrontierB.Blind.slot_le
#print axioms C24.FrontierB.Blind.slot_num
#print axioms C24.FrontierB.Blind.slot_reduce
#print axioms C24.FrontierB.Blind.slot_value_le
#print axioms C24.FrontierB.Blind.split_bound
#print axioms C24.FrontierB.Blind.swap_adj
#print axioms C24.FrontierB.Blind.swap_kron
#print axioms C24.FrontierB.Blind.swap_mul
#print axioms C24.FrontierB.Blind.swap_sq
#print axioms C24.FrontierB.Blind.swap_trace
#print axioms C24.FrontierB.Blind.sym_adj
#print axioms C24.FrontierB.Blind.sym_iso
#print axioms C24.FrontierB.Blind.sym_sq
#print axioms C24.FrontierB.Blind.syn_flip
#print axioms C24.FrontierB.Blind.tag_block
#print axioms C24.FrontierB.Blind.weave_avg
#print axioms C24.FrontierB.Blind.weave_gram
#print axioms C24.FrontierB.Blind.wt_flip
#print axioms C24.FrontierB.Blind.wt_fourier
#print axioms C24.FrontierB.Blind.wt_mul
#print axioms C24.FrontierB.Blind.wt_nonneg
#print axioms C24.FrontierB.Blind.wt_sum
#print axioms C24.FrontierB.Blind.wt_sum_sgn
#print axioms C24.FrontierB.Blind.wt_update
#print axioms C24.FrontierB.Certificate.Data.band
#print axioms C24.FrontierB.Certificate.Data.code
#print axioms C24.FrontierB.Certificate.Data.num_index
#print axioms C24.FrontierB.Certificate.Data.num_lt
#print axioms C24.FrontierB.Certificate.Data.sign
#print axioms C24.FrontierB.Certificate.Data.sum_words
#print axioms C24.FrontierB.Certificate.getD_scalar
#print axioms C24.FrontierB.Certificate.mat_comb
#print axioms C24.FrontierB.Certificate.mat_scalar
#print axioms C24.FrontierB.Certificate.three_middle
#print axioms C24.FrontierB.Certificate.tot_eq
#print axioms C24.FrontierB.ConeSlope.cone_slope
#print axioms C24.FrontierB.ConeSlope.obstruction
#print axioms C24.FrontierB.ConeSlope.sep_varied
#print axioms C24.FrontierB.ConeSlope.weighted
#print axioms C24.FrontierB.Copies.achieve_reindex
#print axioms C24.FrontierB.Copies.ballot_herm
#print axioms C24.FrontierB.Copies.ballot_sq
#print axioms C24.FrontierB.Copies.ballot_value
#print axioms C24.FrontierB.Copies.best_total
#print axioms C24.FrontierB.Copies.blur_cap
#print axioms C24.FrontierB.Copies.blur_density
#print axioms C24.FrontierB.Copies.blur_sep
#print axioms C24.FrontierB.Copies.collision_nonneg
#print axioms C24.FrontierB.Copies.copies_prior
#print axioms C24.FrontierB.Copies.flip_nonneg
#print axioms C24.FrontierB.Copies.flip_reverse
#print axioms C24.FrontierB.Copies.flip_total
#print axioms C24.FrontierB.Copies.like_nonneg
#print axioms C24.FrontierB.Copies.like_reverse
#print axioms C24.FrontierB.Copies.like_total
#print axioms C24.FrontierB.Copies.many_adj
#print axioms C24.FrontierB.Copies.many_iso
#print axioms C24.FrontierB.Copies.many_lift
#print axioms C24.FrontierB.Copies.many_mul
#print axioms C24.FrontierB.Copies.many_one
#print axioms C24.FrontierB.Copies.many_trace
#print axioms C24.FrontierB.Copies.multi_iff
#print axioms C24.FrontierB.Copies.one_iff
#print axioms C24.FrontierB.Copies.ones_le
#print axioms C24.FrontierB.Copies.povm_reindex
#print axioms C24.FrontierB.Copies.predictor
#print axioms C24.FrontierB.Copies.prior_predictor
#print axioms C24.FrontierB.Copies.prod_ones
#print axioms C24.FrontierB.Copies.soft_le
#print axioms C24.FrontierB.Copies.soft_mean
#print axioms C24.FrontierB.Copies.soft_payoff
#print axioms C24.FrontierB.Copies.soft_reverse
#print axioms C24.FrontierB.Copies.soft_step
#print axioms C24.FrontierB.Copies.split_mul
#print axioms C24.FrontierB.Copies.sum_ones
#print axioms C24.FrontierB.Copies.sum_reverse
#print axioms C24.FrontierB.Copies.sum_words
#print axioms C24.FrontierB.Copies.tensor_adj
#print axioms C24.FrontierB.Copies.tensor_density
#print axioms C24.FrontierB.Copies.tensor_diagonal
#print axioms C24.FrontierB.Copies.tensor_many
#print axioms C24.FrontierB.Copies.tensor_mul
#print axioms C24.FrontierB.Copies.tensor_one
#print axioms C24.FrontierB.Copies.tensor_psd
#print axioms C24.FrontierB.Copies.tensor_trace
#print axioms C24.FrontierB.Copies.tensor_two
#print axioms C24.FrontierB.Copies.trace_real
#print axioms C24.FrontierB.Copies.trace_reindex
#print axioms C24.FrontierB.Copies.two_cap
#print axioms C24.FrontierB.Copies.two_iff
#print axioms C24.FrontierB.Copies.vote_congr
#print axioms C24.FrontierB.Copies.vote_eq
#print axioms C24.FrontierB.Copies.vote_le
#print axioms C24.FrontierB.Copies.vote_mono
#print axioms C24.FrontierB.Copies.vote_one
#print axioms C24.FrontierB.Copies.vote_sum
#print axioms C24.FrontierB.EdgeCodes.cyc_inj
#print axioms C24.FrontierB.EdgeCodes.facetPiece_ev
#print axioms C24.FrontierB.EdgeCodes.facet_cap
#print axioms C24.FrontierB.EdgeCodes.facet_den
#print axioms C24.FrontierB.EdgeCodes.facet_diff
#print axioms C24.FrontierB.EdgeCodes.facet_sep
#print axioms C24.FrontierB.EdgeCodes.four
#print axioms C24.FrontierB.EdgeCodes.four_code
#print axioms C24.FrontierB.EdgeCodes.half_density
#print axioms C24.FrontierB.EdgeCodes.low_cap
#print axioms C24.FrontierB.EdgeCodes.pauli_half
#print axioms C24.FrontierB.EdgeCodes.root_half
#print axioms C24.FrontierB.EdgeCodes.root_three
#print axioms C24.FrontierB.EdgeCodes.succ_axis
#print axioms C24.FrontierB.EdgeCodes.sum_cyc
#print axioms C24.FrontierB.EdgeCodes.sum_facet
#print axioms C24.FrontierB.EdgeCodes.three
#print axioms C24.FrontierB.EdgeCodes.three_code
#print axioms C24.FrontierB.Endpoint.binary_contraction
#print axioms C24.FrontierB.Endpoint.defect_zero
#print axioms C24.FrontierB.Endpoint.expand
#print axioms C24.FrontierB.Endpoint.overlap
#print axioms C24.FrontierB.Endpoint.sub_state
#print axioms C24.FrontierB.Endpoint.wrong_word
#print axioms C24.FrontierB.FiveProjective.bound
#print axioms C24.FrontierB.FiveProjective.gather
#print axioms C24.FrontierB.FiveProjective.gather_last
#print axioms C24.FrontierB.FiveProjective.sharp
#print axioms C24.FrontierB.FiveProjective.sq40
#print axioms C24.FrontierB.FiveProjective.unit₁
#print axioms C24.FrontierB.FiveProjective.unit₂
#print axioms C24.FrontierB.FourTwo.bound
#print axioms C24.FrontierB.FourTwo.gather
#print axioms C24.FrontierB.FourTwo.pair
#print axioms C24.FrontierB.FourTwo.sharp
#print axioms C24.FrontierB.FourTwo.unit₁
#print axioms C24.FrontierB.FourTwo.unit₂
#print axioms C24.FrontierB.FourTwo.word_inj
#print axioms C24.FrontierB.Frame.anti
#print axioms C24.FrontierB.Frame.commute
#print axioms C24.FrontierB.Frame.cut_state
#print axioms C24.FrontierB.Frame.dot_comm
#print axioms C24.FrontierB.Frame.exp_lin
#print axioms C24.FrontierB.Frame.exp_pair
#print axioms C24.FrontierB.Frame.flip
#print axioms C24.FrontierB.Frame.herm
#print axioms C24.FrontierB.Frame.lin_add
#print axioms C24.FrontierB.Frame.lin_single
#print axioms C24.FrontierB.Frame.lin_smul
#print axioms C24.FrontierB.Frame.pair_herm
#print axioms C24.FrontierB.Frame.pair_sq
#print axioms C24.FrontierB.Frame.split_ok
#print axioms C24.FrontierB.Frame.split_pay
#print axioms C24.FrontierB.Frame.split_projective
#print axioms C24.FrontierB.Frame.sq
#print axioms C24.FrontierB.Frame.tilt_sq
#print axioms C24.FrontierB.Frame.tr1
#print axioms C24.FrontierB.Frame.tr2
#print axioms C24.FrontierB.Frame.tr3
#print axioms C24.FrontierB.Frame.trace3
#print axioms C24.FrontierB.Frame.trace4
#print axioms C24.FrontierB.Frame.weighted
#print axioms C24.FrontierB.Golden.angle_range
#print axioms C24.FrontierB.Golden.radicand
#print axioms C24.FrontierB.Golden.size_range
#print axioms C24.FrontierB.Jump.below
#print axioms C24.FrontierB.Jump.bound
#print axioms C24.FrontierB.Jump.code_state
#print axioms C24.FrontierB.Jump.dom_diff
#print axioms C24.FrontierB.Jump.dom_total
#print axioms C24.FrontierB.Jump.guess_le
#print axioms C24.FrontierB.Jump.omega_unit
#print axioms C24.FrontierB.Jump.overlap_sq
#print axioms C24.FrontierB.Jump.root
#print axioms C24.FrontierB.Jump.sharp
#print axioms C24.FrontierB.Jump.test_projective
#print axioms C24.FrontierB.Jump.three
#print axioms C24.FrontierB.Jump.total
#print axioms C24.FrontierB.Jump.turn_cross
#print axioms C24.FrontierB.Jump.turn_dot
#print axioms C24.FrontierB.Jump.word_inj
#print axioms C24.FrontierB.Marked.block_bound
#print axioms C24.FrontierB.Marked.direction_mul
#print axioms C24.FrontierB.Marked.equal_angle
#print axioms C24.FrontierB.OneSided.amplitude
#print axioms C24.FrontierB.OneSided.cross_psd
#print axioms C24.FrontierB.OneSided.decode_marginal
#print axioms C24.FrontierB.OneSided.decode_povm
#print axioms C24.FrontierB.OneSided.diagonal_amplitude
#print axioms C24.FrontierB.OneSided.filtered
#print axioms C24.FrontierB.OneSided.second
#print axioms C24.FrontierB.OneSided.share_add
#print axioms C24.FrontierB.OneSided.share_cost
#print axioms C24.FrontierB.OneSided.signSum_star
#print axioms C24.FrontierB.OneSided.test_expand
#print axioms C24.FrontierB.OneSided.test_marginal
#print axioms C24.FrontierB.OneSided.test_sum
#print axioms C24.FrontierB.OneSided.third
#print axioms C24.FrontierB.OneSided.variance
#print axioms C24.FrontierB.PairSigns.average
#print axioms C24.FrontierB.PairSigns.code_eq
#print axioms C24.FrontierB.PairSigns.code_state
#print axioms C24.FrontierB.PairSigns.dot5
#print axioms C24.FrontierB.PairSigns.dot_single
#print axioms C24.FrontierB.PairSigns.half
#print axioms C24.FrontierB.PairSigns.ortho
#print axioms C24.FrontierB.PairSigns.place_inj
#print axioms C24.FrontierB.PairSigns.score_sum
#print axioms C24.FrontierB.PairSigns.separates
#print axioms C24.FrontierB.PairSigns.tilt_ok
#print axioms C24.FrontierB.Qubit.cap
#print axioms C24.FrontierB.Qubit.contraction
#print axioms C24.FrontierB.Qubit.flat_herm
#print axioms C24.FrontierB.Qubit.flat_square
#print axioms C24.FrontierB.Qubit.flat_trace
#print axioms C24.FrontierB.Qubit.signSum_trace
#print axioms C24.FrontierB.Qubit.square_scalar
#print axioms C24.FrontierB.Qubit.square_state
#print axioms C24.FrontierB.Saving.axis_diag
#print axioms C24.FrontierB.Saving.axis_flip
#print axioms C24.FrontierB.Saving.axis_flip_diag
#print axioms C24.FrontierB.Saving.axis_mark
#print axioms C24.FrontierB.Saving.axis_sq
#print axioms C24.FrontierB.Saving.flip_clifford
#print axioms C24.FrontierB.Saving.flip_diag
#print axioms C24.FrontierB.Saving.flip_flip
#print axioms C24.FrontierB.Saving.flip_mul
#print axioms C24.FrontierB.Saving.half_diag
#print axioms C24.FrontierB.Saving.half_mark
#print axioms C24.FrontierB.Saving.half_proj
#print axioms C24.FrontierB.Saving.lead_sq
#print axioms C24.FrontierB.Saving.lead_turn
#print axioms C24.FrontierB.Saving.mark_flip
#print axioms C24.FrontierB.Saving.mark_herm
#print axioms C24.FrontierB.Saving.mark_mul
#print axioms C24.FrontierB.Saving.mark_sq
#print axioms C24.FrontierB.Saving.mul_mark
#print axioms C24.FrontierB.Saving.one_saving
#print axioms C24.FrontierB.Saving.turn_comm
#print axioms C24.FrontierB.Saving.turn_iff
#print axioms C24.FrontierB.Saving.turn_ne
#print axioms C24.FrontierB.Saving.turn_same
#print axioms C24.FrontierB.Saving.turn_turn
#print axioms C24.FrontierB.Saving.turn_twice
#print axioms C24.FrontierB.Star.base
#print axioms C24.FrontierB.Star.cap
#print axioms C24.FrontierB.Star.dual
#print axioms C24.FrontierB.Star.one_dot
#print axioms C24.FrontierB.Star.refute
#print axioms C24.FrontierB.Star.star_code
#print axioms C24.FrontierB.Star.three
#print axioms C24.FrontierB.Star.vec_dot
#print axioms C24.FrontierB.Star.vec_one
#print axioms C24.FrontierB.Star.word_inj
#print axioms C24.FrontierB.Table.bounce_length
#print axioms C24.FrontierB.Table.bounce_norm
#print axioms C24.FrontierB.Table.bounce_vec
#print axioms C24.FrontierB.Table.chop_prob
#print axioms C24.FrontierB.Table.dot_sum
#print axioms C24.FrontierB.Table.filler_sharp
#print axioms C24.FrontierB.Table.five_copy
#print axioms C24.FrontierB.Table.five_hard
#print axioms C24.FrontierB.Table.four_hard
#print axioms C24.FrontierB.Table.good_sound
#print axioms C24.FrontierB.Table.hard_sum
#print axioms C24.FrontierB.Table.mirror_herm
#print axioms C24.FrontierB.Table.mirror_ray
#print axioms C24.FrontierB.Table.mirror_sq
#print axioms C24.FrontierB.Table.mirror_vec
#print axioms C24.FrontierB.Table.place_code
#print axioms C24.FrontierB.Table.proj_herm
#print axioms C24.FrontierB.Table.proj_sq
#print axioms C24.FrontierB.Table.sharp
#print axioms C24.FrontierB.Table.sharp_sum
#print axioms C24.FrontierB.Table.split_dot
#print axioms C24.FrontierB.Table.star_bound
#print axioms C24.FrontierB.Table.star_dot
#print axioms C24.FrontierB.Table.star_dual
#print axioms C24.FrontierB.Table.star_hard
#print axioms C24.FrontierB.Table.table_hard
#print axioms C24.FrontierB.Triangle.dotR_eq
#print axioms C24.FrontierB.Triangle.ent_add
#print axioms C24.FrontierB.Triangle.ent_comm
#print axioms C24.FrontierB.Triangle.ent_mul
#print axioms C24.FrontierB.Triangle.ent_succ
#print axioms C24.FrontierB.Triangle.ent_zero
#print axioms C24.FrontierB.Triangle.getD_addR
#print axioms C24.FrontierB.Triangle.getD_addT
#print axioms C24.FrontierB.Triangle.getD_mulR
#print axioms C24.FrontierB.Triangle.getD_mulT
#print axioms C24.FrontierB.Triangle.getD_tail
#print axioms C24.FrontierB.Triangle.headD_getD
#print axioms C24.FrontierB.Triangle.ip_eq
#print axioms C24.FrontierB.Triangle.lin_succ
#print axioms C24.FrontierB.Triangle.mat_add
#print axioms C24.FrontierB.Triangle.mat_ip
#print axioms C24.FrontierB.Triangle.mat_mul
#print axioms C24.FrontierB.Triangle.mat_nil
#print axioms C24.FrontierB.Triangle.mat_psd
#print axioms C24.FrontierB.Triangle.mat_trace
#print axioms C24.FrontierB.Triangle.psd_quad
#print axioms C24.FrontierB.Triangle.quad_add
#print axioms C24.FrontierB.Triangle.quad_eq
#print axioms C24.FrontierB.Triangle.quad_mul
#print axioms C24.FrontierB.Triangle.quad_outer
#print axioms C24.FrontierB.Triangle.tr_eq
#print axioms C24.FrontierB.Trine.axis_unit
#print axioms C24.FrontierB.Trine.bound
#print axioms C24.FrontierB.Trine.cap_lt
#print axioms C24.FrontierB.Trine.dir_axis
#print axioms C24.FrontierB.Trine.dir_unit
#print axioms C24.FrontierB.Trine.fifteen
#print axioms C24.FrontierB.Trine.hard
#print axioms C24.FrontierB.Trine.pauli_code
#print axioms C24.FrontierB.Trine.score_pair
#print axioms C24.FrontierB.Trine.sharp
#print axioms C24.FrontierB.Trine.spike_dot
#print axioms C24.FrontierB.Trine.test_pay
#print axioms C24.FrontierB.Trine.test_projective
#print axioms C24.FrontierB.Trine.two
#print axioms C24.FrontierB.Trine.word_inj
#print axioms C24.FrontierB.Triples.Labels.add_ne
#print axioms C24.FrontierB.Triples.Labels.flag_ext
#print axioms C24.FrontierB.Triples.Labels.lab_third
#print axioms C24.FrontierB.Triples.Labels.pair_ext
#print axioms C24.FrontierB.Triples.Labels.pt_inj
#print axioms C24.FrontierB.Triples.Labels.pt_sum
#print axioms C24.FrontierB.Triples.Labels.syn_base
#print axioms C24.FrontierB.Triples.Labels.syn_hit
#print axioms C24.FrontierB.Triples.Labels.syn_line
#print axioms C24.FrontierB.Triples.Labels.syn_word
#print axioms C24.FrontierB.Triples.Labels.syn_xor
#print axioms C24.FrontierB.Triples.Labels.word_off
#print axioms C24.FrontierB.Triples.Labels.word_on
#print axioms C24.FrontierB.Triples.ball_sub
#print axioms C24.FrontierB.Triples.blockTest_ev
#print axioms C24.FrontierB.Triples.blockTest_povm
#print axioms C24.FrontierB.Triples.block_score
#print axioms C24.FrontierB.Triples.const_ev
#print axioms C24.FrontierB.Triples.count_le
#print axioms C24.FrontierB.Triples.dir_dot
#print axioms C24.FrontierB.Triples.ev_plus
#print axioms C24.FrontierB.Triples.ev_rho
#print axioms C24.FrontierB.Triples.ev_sums
#print axioms C24.FrontierB.Triples.ev_tag
#print axioms C24.FrontierB.Triples.flag_card
#print axioms C24.FrontierB.Triples.frame_bound
#print axioms C24.FrontierB.Triples.joint
#print axioms C24.FrontierB.Triples.labels
#print axioms C24.FrontierB.Triples.lift_psd
#print axioms C24.FrontierB.Triples.mass
#print axioms C24.FrontierB.Triples.probe_ev
#print axioms C24.FrontierB.Triples.probe_povm
#print axioms C24.FrontierB.Triples.rho_density
#print axioms C24.FrontierB.Triples.separate
#print axioms C24.FrontierB.Triples.signed_unit
#print axioms C24.FrontierB.Triples.sum_unique
#print axioms C24.FrontierB.Triples.tau_density
#print axioms C24.FrontierB.Word.Family.lower
#print axioms C24.FrontierB.Word.Sector.mix
#print axioms C24.FrontierB.Word.Sector.obstruction
#print axioms C24.FrontierB.Word.Sector.of_sharp
#print axioms C24.FrontierB.Word.active_ratio
#print axioms C24.FrontierB.Word.active_top
#print axioms C24.FrontierB.Word.class_word
#print axioms C24.FrontierB.Word.coin_word
#print axioms C24.FrontierB.Word.dist_one
#print axioms C24.FrontierB.Word.dist_two
#print axioms C24.FrontierB.Word.double_top
#print axioms C24.FrontierB.Word.envelope_mono
#print axioms C24.FrontierB.Word.errors_dist
#print axioms C24.FrontierB.Word.even_dist
#print axioms C24.FrontierB.Word.family_one
#print axioms C24.FrontierB.Word.family_three
#print axioms C24.FrontierB.Word.family_two
#print axioms C24.FrontierB.Word.family_zero
#print axioms C24.FrontierB.Word.idle_ratio
#print axioms C24.FrontierB.Word.idle_small
#print axioms C24.FrontierB.Word.noisy_sector
#print axioms C24.FrontierB.Word.parity_card
#print axioms C24.FrontierB.Word.parity_mul
#print axioms C24.FrontierB.Word.parity_or
#print axioms C24.FrontierB.Word.parity_self
#print axioms C24.FrontierB.Word.perfect_sector
#print axioms C24.FrontierB.Word.pgm
#print axioms C24.FrontierB.Word.pgm_parity
#print axioms C24.FrontierB.Word.pgm_symm
#print axioms C24.FrontierB.Word.place
#print axioms C24.FrontierB.Word.pr_nonneg
#print axioms C24.FrontierB.Word.pr_sum
#print axioms C24.FrontierB.Word.prior_test
#print axioms C24.FrontierB.Word.prior_word
#print axioms C24.FrontierB.Word.root_scale
#print axioms C24.FrontierB.Word.success_le
#print axioms C24.FrontierB.Word.word_minimax
#print axioms C24.FrontierB.Word.word_to_bit
#print axioms C24.MarkedGame.aligned_bound
#print axioms C24.MarkedGame.bias_ge_cost
#print axioms C24.MarkedGame.bias_ge_inv_sqrt
#print axioms C24.MarkedGame.by_mark
#print axioms C24.MarkedGame.cost_nonneg
#print axioms C24.MarkedGame.single_measurement
#print axioms C24.MarkedGame.square_measurement
#print axioms C24.MarkedGame.weight_nonneg
#print axioms C24.MarkedGame.weight_sum
#print axioms C24.MultiCopyPointwiseConjectureAt.pure
#print axioms C24.PointwiseConjectureAt.of_larger_memory
#print axioms C24.blockBias_integer
#print axioms C24.blockBias_sq_le
#print axioms C24.clifford_block_bias
#print axioms C24.clifford_block_upper
#print axioms C24.code_distance_bound
#print axioms C24.conditional_parity_bound
#print axioms C24.conditional_parity_bound_saved
#print axioms C24.curveNoise_bijOn
#print axioms C24.fixedSlope_cone_lower
#print axioms C24.fixedSlope_five_gt
#print axioms C24.fixedSlope_four_gt
#print axioms C24.fixedSlope_three_gt
#print axioms C24.golden_ratio_large
#print axioms C24.golden_ratio_small
#print axioms C24.marked_curve_sub_golden
#print axioms C24.marked_triple_code
#print axioms C24.marked_triple_frequently
#print axioms C24.marked_triple_scaling
#print axioms C24.memory_jump_3
#print axioms C24.min_failing_m_eq_two
#print axioms C24.min_failing_m_isLeast
#print axioms C24.min_failing_n_three_m_two
#print axioms C24.min_failing_nm_at_three_quarters
#print axioms C24.min_failing_nm_at_three_quarters_isLeast
#print axioms C24.mixed_n3_phase_diagram
#print axioms C24.mixed_n4_phase_diagram
#print axioms C24.multiCopyPure_one_iff
#print axioms C24.multiCopy_one_iff
#print axioms C24.multiCopy_word_error_upper
#print axioms C24.multiWordObstruction_blur
#print axioms C24.multiWordObstruction_le
#print axioms C24.not_multiCopyPointwiseConjectureAt_2_103_49
#print axioms C24.not_multiCopyPointwiseConjectureAt_2_28_24
#print axioms C24.not_multiCopyPurePointwiseConjectureAt_2_103_49
#print axioms C24.not_pointwiseConjectureAt_3_2_p45
#print axioms C24.not_pointwiseConjectureAt_3_of_threshold
#print axioms C24.not_pointwiseConjectureAt_4_2_family
#print axioms C24.not_pointwiseConjectureAt_4_3_p23_25
#print axioms C24.not_pointwiseConjectureAt_4_of_threshold
#print axioms C24.not_pointwiseConjectureAt_5_2_p34
#print axioms C24.not_pointwiseConjectureAt_5_4_p10_11
#print axioms C24.not_pointwiseConjectureAt_6_5_p25_27
#print axioms C24.not_purePointwiseConjectureAt_3_2_p45
#print axioms C24.not_purePointwiseConjectureAt_3_3_jump
#print axioms C24.not_purePointwiseConjectureAt_4_2_family
#print axioms C24.not_purePointwiseConjectureAt_4_3_p23_25
#print axioms C24.not_purePointwiseConjectureAt_5_2_p34
#print axioms C24.not_purePointwiseConjectureAt_5_4_p10_11
#print axioms C24.not_purePointwiseConjectureAt_6_5_p25_27
#print axioms C24.one_qubit_bias_bound
#print axioms C24.one_sided_filter
#print axioms C24.one_sided_filter_constant
#print axioms C24.one_sided_filter_error
#print axioms C24.one_sided_filter_scaling
#print axioms C24.pointwiseConjectureAt_3_2_endpoint
#print axioms C24.pointwiseConjectureAt_lt_two_qubits
#print axioms C24.pointwiseConjectureAt_one_qubit
#print axioms C24.pointwiseConjectureAt_perfect
#print axioms C24.pointwiseConjectureAt_rank_endpoint
#print axioms C24.pointwiseConjectureAt_zero_qubits
#print axioms C24.purePointwiseConjectureAt_3_2_endpoint
#print axioms C24.pure_projective_3_2_p45
#print axioms C24.pure_projective_3_3_jump
#print axioms C24.pure_projective_4_2_family
#print axioms C24.pure_projective_4_3_p23_25
#print axioms C24.pure_projective_5_2_p34
#print axioms C24.pure_projective_5_4_p10_11
#print axioms C24.pure_projective_6_5_p25_27
#print axioms C24.three_saved_bias
#print axioms C24.three_saving_attained
#print axioms C24.three_saving_constant
#print axioms C24.three_saving_projective
#print axioms C24.two_saving_code
#print axioms C24.universal_word_error_upper
#print axioms C24.wordObstruction_le
#print axioms C24.wordObstruction_lower
#print axioms C24.worstMultiWordError_bounds
#print axioms C24.worstWordError_le
#print axioms C24.worstWordError_scaling
#print axioms C24.zero_qubit_bound

#check @C24.MarkedGame.aligned_bound
#check @C24.MarkedGame.bias_ge_cost
#check @C24.MarkedGame.bias_ge_inv_sqrt
#check @C24.MultiCopyPointwiseConjectureAt.pure
#check @C24.PointwiseConjectureAt.of_larger_memory
#check @C24.blockBias_integer
#check @C24.blockBias_sq_le
#check @C24.clifford_block_bias
#check @C24.clifford_block_upper
#check @C24.code_distance_bound
#check @C24.conditional_parity_bound
#check @C24.conditional_parity_bound_saved
#check @C24.curveNoise_bijOn
#check @C24.fixedSlope_cone_lower
#check @C24.fixedSlope_five_gt
#check @C24.fixedSlope_four_gt
#check @C24.fixedSlope_three_gt
#check @C24.golden_ratio_large
#check @C24.golden_ratio_small
#check @C24.marked_curve_sub_golden
#check @C24.marked_triple_code
#check @C24.marked_triple_frequently
#check @C24.marked_triple_scaling
#check @C24.memory_jump_3
#check @C24.min_failing_m_eq_two
#check @C24.min_failing_m_isLeast
#check @C24.min_failing_n_three_m_two
#check @C24.min_failing_nm_at_three_quarters
#check @C24.min_failing_nm_at_three_quarters_isLeast
#check @C24.mixed_n3_phase_diagram
#check @C24.mixed_n4_phase_diagram
#check @C24.multiCopyPure_one_iff
#check @C24.multiCopy_one_iff
#check @C24.multiCopy_word_error_upper
#check @C24.multiWordObstruction_blur
#check @C24.not_multiCopyPointwiseConjectureAt_2_103_49
#check @C24.not_multiCopyPointwiseConjectureAt_2_28_24
#check @C24.not_multiCopyPurePointwiseConjectureAt_2_103_49
#check @C24.not_pointwiseConjectureAt_3_2_p45
#check @C24.not_pointwiseConjectureAt_3_of_threshold
#check @C24.not_pointwiseConjectureAt_4_2_family
#check @C24.not_pointwiseConjectureAt_4_3_p23_25
#check @C24.not_pointwiseConjectureAt_4_of_threshold
#check @C24.not_pointwiseConjectureAt_5_2_p34
#check @C24.not_pointwiseConjectureAt_5_4_p10_11
#check @C24.not_pointwiseConjectureAt_6_5_p25_27
#check @C24.not_purePointwiseConjectureAt_3_2_p45
#check @C24.not_purePointwiseConjectureAt_3_3_jump
#check @C24.not_purePointwiseConjectureAt_4_2_family
#check @C24.not_purePointwiseConjectureAt_4_3_p23_25
#check @C24.not_purePointwiseConjectureAt_5_2_p34
#check @C24.not_purePointwiseConjectureAt_5_4_p10_11
#check @C24.not_purePointwiseConjectureAt_6_5_p25_27
#check @C24.one_qubit_bias_bound
#check @C24.one_sided_filter
#check @C24.one_sided_filter_constant
#check @C24.one_sided_filter_error
#check @C24.one_sided_filter_scaling
#check @C24.pointwiseConjectureAt_3_2_endpoint
#check @C24.pointwiseConjectureAt_lt_two_qubits
#check @C24.pointwiseConjectureAt_one_qubit
#check @C24.pointwiseConjectureAt_perfect
#check @C24.pointwiseConjectureAt_rank_endpoint
#check @C24.pointwiseConjectureAt_zero_qubits
#check @C24.purePointwiseConjectureAt_3_2_endpoint
#check @C24.pure_projective_3_2_p45
#check @C24.pure_projective_3_3_jump
#check @C24.pure_projective_4_2_family
#check @C24.pure_projective_4_3_p23_25
#check @C24.pure_projective_5_2_p34
#check @C24.pure_projective_5_4_p10_11
#check @C24.pure_projective_6_5_p25_27
#check @C24.three_saved_bias
#check @C24.three_saving_attained
#check @C24.three_saving_constant
#check @C24.three_saving_projective
#check @C24.two_saving_code
#check @C24.universal_word_error_upper
#check @C24.worstMultiWordError_bounds
#check @C24.worstWordError_le
#check @C24.worstWordError_scaling
#check @C24.zero_qubit_bound

#print C24.wordError
#print C24.worstWordError
#print C24.wordObstruction
#print C24.tensorCopy
#print C24.copyEquiv
#print C24.multiCopy
#print C24.MultiCopyPointwiseConjectureAt
#print C24.MultiCopyPurePointwiseConjectureAt
#print C24.copyLike
#print C24.copyFlip
#print C24.copyError
#print C24.copyCollision
#print C24.multiWordObstruction
#print C24.worstMultiWordError

-- Traverse the imported project modules, independently of the public list.
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut todo : Array Name := #[]
  let mut mods : Array Name := #[]
  let mut proofCount := 0
  let mut exports : Array String := #[]
  let mut frontierProofCount := 0
  let mut frontierCount := 0
  let mut projectNames : NameSet := {}
  let mut frontierNames : NameSet := {}
  let mut publicNames : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m == `Defs || m.getRoot == `Pure || m.getRoot == `Wave2 || m.getRoot == `Frontier || m.getRoot == `FrontierB then
      mods := mods.push m
      let data := env.header.moduleData[i]!
      if data.constNames.size != data.constants.size then throwError "Incomplete module {m}"
      for n in data.constNames, raw in data.constants do
        if n != raw.name then throwError "Misaligned module entries in {m}"
        let some ci := kernel.find? n | throwError "Missing project constant {n}"
        todo := todo.push n
        if projectNames.contains n then
          if ci.type != raw.type || ci.value? (allowOpaque := true) != raw.value? (allowOpaque := true) then
            throwError "Conflicting declarations for {n} in {m}"
          logInfo m!"Shared declaration {n} in {m}, identical type and body"
        projectNames := projectNames.insert n
        if ci matches .axiomInfo _ then throwError "Unproved project constant {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Non-total project constant {n}"
        if m.getRoot == `FrontierB then
          frontierCount := frontierCount + 1
          frontierNames := frontierNames.insert n
        if ci matches .thmInfo _ then
          proofCount := proofCount + 1
          if m.getRoot == `FrontierB then
            frontierProofCount := frontierProofCount + 1
            if !n.isInternal && !isPrivateName n then
              publicNames := publicNames.insert n
              let deps ← Lean.collectAxioms n
              for dep in deps do
                if !allowed.contains dep then throwError "Unexpected assumption {dep} in {n}"
              let detail := String.intercalate "," (deps.toList.map toString)
              exports := exports.push s!"{n}\t{m}\t{detail}"
  let count := todo.size
  let mut visited : NameSet := {}
  let mut found : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := kernel.find? n | throwError "Missing dependency {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Non-total dependency {n}"
    if ci matches .axiomInfo _ then
      if !allowed.contains n then throwError "Unexpected assumption {n}"
      found := found.push n
    for d in ci.type.getUsedConstants do todo := todo.push d
    if let some v := ci.value? (allowOpaque := true) then
      for d in v.getUsedConstants do todo := todo.push d
    if let .inductInfo ind := ci then
      for d in ind.ctors do todo := todo.push d
    if let .recInfo recursor := ci then
      for d in recursor.all do todo := todo.push d
  if count == 0 || proofCount == 0 || found.size != allowed.size then
    throwError "Empty or unexpected dependency closure"
  if exports.isEmpty then throwError "No public FrontierB theorems"
  IO.FS.writeFile "logs/compiled.tsv" (String.intercalate "\n" exports.toList ++ "\n")
  IO.FS.writeFile "logs/imported_modules.txt"
    (String.intercalate "\n" (mods.toList.map toString) ++ "\n")
  logInfo m!"Checked {mods.size} modules {mods}"
  logInfo m!"Checked {frontierCount} FrontierB entries, {frontierNames.size} distinct constants, including {frontierProofCount} theorem entries"
  logInfo m!"Found {exports.size} public FrontierB theorem entries with {publicNames.size} distinct names"
  logInfo m!"Checked {count} project entries, {projectNames.size} distinct constants, including {proofCount} theorem entries"
  logInfo m!"Dependency closure {visited.size} constants, assumptions {found}"
