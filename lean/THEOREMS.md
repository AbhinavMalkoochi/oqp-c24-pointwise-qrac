# Index of the Frontier library

496 named proofs in 76 modules, comprising 69 theorem declarations and 427 lemmas. Each name links to its Lean source. A module appears in one group even when several groups use it.

The [aggregate](Frontier.lean) contains only imports. Running [verify.sh](../verify.sh) checks the assumptions of the full dependency graph of the project, which contains every theorem listed here.

## Rational codes and their dual certificates

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.ray_herm`](Frontier/Rays.lean#L15) | Rays line 15 | lemma |
| [`C24.Frontier.ray_state`](Frontier/Rays.lean#L19) | Rays line 19 | lemma |
| [`C24.Frontier.ray_proj`](Frontier/Rays.lean#L28) | Rays line 28 | lemma |
| [`C24.Frontier.ray_orth`](Frontier/Rays.lean#L37) | Rays line 37 | lemma |
| [`C24.Frontier.orth_rev`](Frontier/Rays.lean#L44) | Rays line 44 | lemma |
| [`C24.Frontier.ray_prob`](Frontier/Rays.lean#L50) | Rays line 50 | lemma |
| [`C24.Frontier.yes_correct`](Frontier/Rays.lean#L58) | Rays line 58 | lemma |
| [`C24.Frontier.basis_exact`](Frontier/Rays.lean#L68) | Rays line 68 | lemma |
| [`C24.Frontier.basis_state`](Frontier/Rays.lean#L79) | Rays line 79 | lemma |
| [`C24.Frontier.complete`](Frontier/Rays.lean#L87) | Rays line 87 | lemma |
| [`C24.Frontier.refutePure`](Frontier/Rays.lean#L136) | Rays line 136 | lemma |
| [`C24.Frontier.qf_pos`](Frontier/Quadratic.lean#L13) | Quadratic line 13 | lemma |
| [`C24.Frontier.qf_scale`](Frontier/Quadratic.lean#L17) | Quadratic line 17 | lemma |
| [`C24.Frontier.qf_split`](Frontier/Quadratic.lean#L22) | Quadratic line 22 | lemma |
| [`C24.Frontier.qf_sum`](Frontier/Quadratic.lean#L31) | Quadratic line 31 | lemma |
| [`C24.Frontier.singled_out`](Frontier/Quadratic.lean#L47) | Quadratic line 47 | lemma |
| [`C24.Frontier.Cone.key_inj`](Frontier/ConeDual.lean#L20) | ConeDual line 20 | lemma |
| [`C24.Frontier.Cone.Cert.weights`](Frontier/ConeDual.lean#L56) | ConeDual line 56 | lemma |
| [`C24.Frontier.Cone.Cert.weight_sum`](Frontier/ConeDual.lean#L62) | ConeDual line 62 | lemma |
| [`C24.Frontier.Cone.Cert.fp_le`](Frontier/ConeDual.lean#L70) | ConeDual line 70 | lemma |
| [`C24.Frontier.Cone.Cert.loss_pos`](Frontier/ConeDual.lean#L79) | ConeDual line 79 | lemma |
| [`C24.Frontier.Cone.Cert.loss_le`](Frontier/ConeDual.lean#L83) | ConeDual line 83 | lemma |
| [`C24.Frontier.Cone.Cert.loss_hot`](Frontier/ConeDual.lean#L90) | ConeDual line 90 | lemma |
| [`C24.Frontier.Cone.Cert.loss_zero`](Frontier/ConeDual.lean#L97) | ConeDual line 97 | lemma |
| [`C24.Frontier.Cone.Cert.origin`](Frontier/ConeDual.lean#L107) | ConeDual line 107 | lemma |
| [`C24.Frontier.Cone.Cert.singleton`](Frontier/ConeDual.lean#L116) | ConeDual line 116 | lemma |
| [`C24.Frontier.Cone.Cert.dual`](Frontier/ConeDual.lean#L134) | ConeDual line 134 | lemma |
| [`C24.Frontier.Cone.Cert.error_score`](Frontier/ConeBound.lean#L14) | ConeBound line 14 | lemma |
| [`C24.Frontier.Cone.Cert.fp_sum`](Frontier/ConeBound.lean#L19) | ConeBound line 19 | lemma |
| [`C24.Frontier.Cone.Cert.loss_sum`](Frontier/ConeBound.lean#L26) | ConeBound line 26 | lemma |
| [`C24.Frontier.Cone.Cert.prob`](Frontier/ConeBound.lean#L34) | ConeBound line 34 | lemma |
| [`C24.Frontier.Cone.Cert.dual_ray`](Frontier/ConeBound.lean#L37) | ConeBound line 37 | lemma |
| [`C24.Frontier.Cone.Cert.obstruction`](Frontier/ConeBound.lean#L53) | ConeBound line 53 | lemma |
| [`C24.Frontier.Cone.spike_sum`](Frontier/ConeVectors.lean#L15) | ConeVectors line 15 | lemma |
| [`C24.Frontier.Cone.spike_dot`](Frontier/ConeVectors.lean#L18) | ConeVectors line 18 | lemma |
| [`C24.Frontier.Cone.coord_dot`](Frontier/ConeVectors.lean#L29) | ConeVectors line 29 | lemma |
| [`C24.Frontier.Cone.flat_dot`](Frontier/ConeVectors.lean#L39) | ConeVectors line 39 | lemma |
| [`C24.Frontier.Cone.flat_self`](Frontier/ConeVectors.lean#L45) | ConeVectors line 45 | lemma |
| [`C24.Frontier.Cone.Shape.line_dot`](Frontier/ConeVectors.lean#L82) | ConeVectors line 82 | lemma |
| [`C24.Frontier.Cone.Shape.e_line`](Frontier/ConeVectors.lean#L88) | ConeVectors line 88 | lemma |
| [`C24.Frontier.Cone.Shape.e_self`](Frontier/ConeVectors.lean#L92) | ConeVectors line 92 | lemma |
| [`C24.Frontier.Cone.Shape.u_self`](Frontier/ConeVectors.lean#L96) | ConeVectors line 96 | lemma |
| [`C24.Frontier.Cone.Shape.v_self`](Frontier/ConeVectors.lean#L99) | ConeVectors line 99 | lemma |
| [`C24.Frontier.Cone.Shape.t_self`](Frontier/ConeVectors.lean#L102) | ConeVectors line 102 | lemma |
| [`C24.Frontier.Cone.Shape.v_sum`](Frontier/ConeVectors.lean#L105) | ConeVectors line 105 | lemma |
| [`C24.Frontier.Cone.Readout.sharp`](Frontier/ConeReadout.lean#L19) | ConeReadout line 19 | lemma |
| [`C24.Frontier.Cone.Readout.grow`](Frontier/ConeReadout.lean#L25) | ConeReadout line 25 | lemma |
| [`C24.Frontier.Cone.Shape.readout`](Frontier/ConeReadout.lean#L62) | ConeReadout line 62 | lemma |
| [`C24.Frontier.Cone.Shape.sharp`](Frontier/ConeReadout.lean#L86) | ConeReadout line 86 | lemma |
| [`C24.Frontier.Cone.Shape.witness`](Frontier/ConeReadout.lean#L109) | ConeReadout line 109 | lemma |
| [`C24.Frontier.Cone.labels`](Frontier/ShortCodes.lean#L99) | ShortCodes line 99 | lemma |
| [`C24.pure_projective_3_3`](Frontier/ShortCodes.lean#L115) | ShortCodes line 115 | theorem |
| [`C24.pure_projective_4_4`](Frontier/ShortCodes.lean#L125) | ShortCodes line 125 | theorem |
| [`C24.not_purePointwiseConjectureAt_3_3`](Frontier/ShortCodes.lean#L135) | ShortCodes line 135 | theorem |
| [`C24.not_pointwiseConjectureAt_3_3`](Frontier/ShortCodes.lean#L139) | ShortCodes line 139 | theorem |
| [`C24.not_purePointwiseConjectureAt_4_4`](Frontier/ShortCodes.lean#L142) | ShortCodes line 142 | theorem |
| [`C24.not_pointwiseConjectureAt_4_4`](Frontier/ShortCodes.lean#L146) | ShortCodes line 146 | theorem |
| [`C24.one_bit_error`](Frontier/ShortCodes.lean#L150) | ShortCodes line 150 | theorem |
| [`C24.pointwiseConjectureAt_le_two`](Frontier/ShortCodes.lean#L162) | ShortCodes line 162 | theorem |
| [`C24.min_failing_n_eq_three`](Frontier/ShortCodes.lean#L172) | ShortCodes line 172 | theorem |

## Shared mixed-state operations and qubit tests

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.density.mix`](Frontier/Mixed.lean#L25) | Mixed line 25 | lemma |
| [`C24.Frontier.ev_mix`](Frontier/Mixed.lean#L31) | Mixed line 31 | lemma |
| [`C24.Frontier.score_mix`](Frontier/Mixed.lean#L37) | Mixed line 37 | lemma |
| [`C24.Frontier.Sep.weaken`](Frontier/Mixed.lean#L49) | Mixed line 49 | lemma |
| [`C24.Frontier.Sep.mix`](Frontier/Mixed.lean#L55) | Mixed line 55 | lemma |
| [`C24.Frontier.Sep.classical`](Frontier/Mixed.lean#L65) | Mixed line 65 | lemma |
| [`C24.Frontier.Sep.ofSharp`](Frontier/Mixed.lean#L76) | Mixed line 76 | lemma |
| [`C24.Frontier.Sep.changeIndex`](Frontier/Mixed.lean#L83) | Mixed line 83 | lemma |
| [`C24.Frontier.Sep.fit`](Frontier/Mixed.lean#L89) | Mixed line 89 | lemma |
| [`C24.Frontier.mixed_refutation`](Frontier/Mixed.lean#L141) | Mixed line 141 | lemma |
| [`C24.Frontier.det_pvm`](Frontier/CliffordBits.lean#L14) | CliffordBits line 14 | lemma |
| [`C24.Frontier.det_ev`](Frontier/CliffordBits.lean#L17) | CliffordBits line 17 | lemma |
| [`C24.Frontier.flags_ev`](Frontier/CliffordBits.lean#L21) | CliffordBits line 21 | lemma |
| [`C24.Frontier.density.lift`](Frontier/CliffordBits.lean#L26) | CliffordBits line 26 | lemma |
| [`C24.Frontier.proj_trace`](Frontier/CliffordBits.lean#L30) | CliffordBits line 30 | lemma |
| [`C24.Frontier.proj_ev`](Frontier/CliffordBits.lean#L35) | CliffordBits line 35 | lemma |
| [`C24.Frontier.proj_density`](Frontier/CliffordBits.lean#L43) | CliffordBits line 43 | lemma |
| [`C24.Frontier.pauli_ev`](Frontier/CliffordBits.lean#L46) | CliffordBits line 46 | lemma |
| [`C24.Frontier.Coin.flag_sep`](Frontier/CliffordBits.lean#L83) | CliffordBits line 83 | lemma |
| [`C24.Frontier.axis_den`](Frontier/CliffordBits.lean#L108) | CliffordBits line 108 | lemma |
| [`C24.Frontier.axis_ev`](Frontier/CliffordBits.lean#L116) | CliffordBits line 116 | lemma |
| [`C24.Frontier.ball_den`](Frontier/PauliPlane.lean#L12) | PauliPlane line 12 | lemma |
| [`C24.Frontier.ball_ev`](Frontier/PauliPlane.lean#L17) | PauliPlane line 17 | lemma |
| [`C24.Frontier.plane_eq`](Frontier/PauliPlane.lean#L25) | PauliPlane line 25 | lemma |
| [`C24.Frontier.plane_den`](Frontier/PauliPlane.lean#L29) | PauliPlane line 29 | lemma |
| [`C24.Frontier.spin_pay`](Frontier/PauliPlane.lean#L34) | PauliPlane line 34 | lemma |
| [`C24.Frontier.spin_projective`](Frontier/PauliPlane.lean#L38) | PauliPlane line 38 | lemma |
| [`C24.Frontier.spin_ev`](Frontier/PauliPlane.lean#L53) | PauliPlane line 53 | lemma |
| [`C24.Frontier.spin_plane`](Frontier/PauliPlane.lean#L58) | PauliPlane line 58 | lemma |
| [`C24.Frontier.spin_x`](Frontier/PauliPlane.lean#L63) | PauliPlane line 63 | lemma |
| [`C24.Frontier.spin_z`](Frontier/PauliPlane.lean#L67) | PauliPlane line 67 | lemma |

## The four-bit interval

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.Four.self`](Frontier/FourMatching.lean#L20) | FourMatching line 20 | lemma |
| [`C24.Frontier.Four.other`](Frontier/FourMatching.lean#L22) | FourMatching line 22 | lemma |
| [`C24.Frontier.Four.inj`](Frontier/FourMatching.lean#L25) | FourMatching line 25 | lemma |
| [`C24.Frontier.Four.axis_id`](Frontier/FourMatching.lean#L36) | FourMatching line 36 | lemma |
| [`C24.Frontier.Four.axis_inj`](Frontier/FourMatching.lean#L37) | FourMatching line 37 | lemma |
| [`C24.Frontier.Four.balance`](Frontier/FourMatching.lean#L39) | FourMatching line 39 | lemma |
| [`C24.Frontier.Four.cap.fit`](Frontier/FourMatching.lean#L48) | FourMatching line 48 | lemma |
| [`C24.Frontier.Four.cap.mix`](Frontier/FourMatching.lean#L72) | FourMatching line 72 | lemma |
| [`C24.Frontier.Four.cap.mono`](Frontier/FourMatching.lean#L80) | FourMatching line 80 | lemma |
| [`C24.Frontier.Four.flag_sep`](Frontier/FourMatching.lean#L85) | FourMatching line 85 | lemma |
| [`C24.Frontier.Four.flag_cap`](Frontier/FourMatching.lean#L89) | FourMatching line 89 | lemma |
| [`C24.Frontier.Four.face_pvm`](Frontier/FourMatching.lean#L97) | FourMatching line 97 | lemma |
| [`C24.Frontier.Four.piece_den`](Frontier/FourMatching.lean#L109) | FourMatching line 109 | lemma |
| [`C24.Frontier.Four.face_den`](Frontier/FourMatching.lean#L112) | FourMatching line 112 | lemma |
| [`C24.Frontier.Four.piece_ev`](Frontier/FourMatching.lean#L119) | FourMatching line 119 | lemma |
| [`C24.Frontier.Four.face_sep`](Frontier/FourMatching.lean#L133) | FourMatching line 133 | lemma |
| [`C24.Frontier.Four.face_pair`](Frontier/FourDual.lean#L16) | FourDual line 16 | lemma |
| [`C24.Frontier.Four.erase_ite`](Frontier/FourDual.lean#L33) | FourDual line 33 | lemma |
| [`C24.Frontier.Four.rearrange`](Frontier/FourDual.lean#L39) | FourDual line 39 | lemma |
| [`C24.Frontier.Four.face_local`](Frontier/FourDual.lean#L55) | FourDual line 55 | lemma |
| [`C24.Frontier.Four.face_cap`](Frontier/FourDual.lean#L64) | FourDual line 64 | lemma |
| [`C24.Frontier.Four.balanced_den`](Frontier/FourDual.lean#L78) | FourDual line 78 | lemma |
| [`C24.Frontier.Four.balanced_sep`](Frontier/FourDual.lean#L84) | FourDual line 84 | lemma |
| [`C24.Frontier.Four.balanced_diff`](Frontier/FourDual.lean#L90) | FourDual line 90 | lemma |
| [`C24.Frontier.Four.balanced_pair`](Frontier/FourDual.lean#L101) | FourDual line 101 | lemma |
| [`C24.Frontier.Four.balanced_cap`](Frontier/FourDual.lean#L108) | FourDual line 108 | lemma |
| [`C24.Frontier.Four.classical_cap`](Frontier/FourDual.lean#L118) | FourDual line 118 | lemma |
| [`C24.Frontier.Four.endpoint_sep`](Frontier/Intervals.lean#L13) | Intervals line 13 | lemma |
| [`C24.Frontier.Four.endpoint_cap`](Frontier/Intervals.lean#L18) | Intervals line 18 | lemma |
| [`C24.Frontier.Four.sqrt_strict`](Frontier/Intervals.lean#L21) | Intervals line 21 | lemma |
| [`C24.Frontier.Four.low`](Frontier/Intervals.lean#L25) | Intervals line 25 | lemma |
| [`C24.Frontier.Four.high`](Frontier/Intervals.lean#L42) | Intervals line 42 | lemma |
| [`C24.projective_4_5_p45`](Frontier/Intervals.lean#L63) | Intervals line 63 | theorem |
| [`C24.n4_disproof_interval`](Frontier/Intervals.lean#L71) | Intervals line 71 | theorem |

## The six-qubit pure code and the least length at three quarters

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.Nine.suffix_inj`](Frontier/Walsh.lean#L15) | Walsh line 15 | lemma |
| [`C24.Frontier.Nine.flat`](Frontier/Walsh.lean#L23) | Walsh line 23 | lemma |
| [`C24.Frontier.Nine.same`](Frontier/Walsh.lean#L26) | Walsh line 26 | lemma |
| [`C24.Frontier.Nine.low_unit`](Frontier/Walsh.lean#L33) | Walsh line 33 | lemma |
| [`C24.Frontier.Nine.high_unit`](Frontier/Walsh.lean#L38) | Walsh line 38 | lemma |
| [`C24.Frontier.Nine.low_high`](Frontier/Walsh.lean#L44) | Walsh line 44 | lemma |
| [`C24.Frontier.Nine.high_high`](Frontier/Walsh.lean#L50) | Walsh line 50 | lemma |
| [`C24.Frontier.Nine.flip_herm`](Frontier/Walsh.lean#L66) | Walsh line 66 | lemma |
| [`C24.Frontier.Nine.flip_sq`](Frontier/Walsh.lean#L70) | Walsh line 70 | lemma |
| [`C24.Frontier.Nine.meter_pvm`](Frontier/Walsh.lean#L76) | Walsh line 76 | lemma |
| [`C24.Frontier.Nine.meter_zero`](Frontier/Walsh.lean#L87) | Walsh line 87 | lemma |
| [`C24.Frontier.Nine.meter_ev`](Frontier/Walsh.lean#L95) | Walsh line 95 | lemma |
| [`C24.Frontier.Nine.tail_inj`](Frontier/NineBank.lean#L21) | NineBank line 21 | lemma |
| [`C24.Frontier.Nine.word_inj`](Frontier/NineBank.lean#L29) | NineBank line 29 | lemma |
| [`C24.Frontier.Nine.kron_ket`](Frontier/NineBank.lean#L45) | NineBank line 45 | lemma |
| [`C24.Frontier.Nine.first_pvm`](Frontier/NineBank.lean#L54) | NineBank line 54 | lemma |
| [`C24.Frontier.Nine.last_pvm`](Frontier/NineBank.lean#L61) | NineBank line 61 | lemma |
| [`C24.Frontier.Nine.first_ev`](Frontier/NineBank.lean#L68) | NineBank line 68 | lemma |
| [`C24.Frontier.Nine.last_ev`](Frontier/NineBank.lean#L72) | NineBank line 72 | lemma |
| [`C24.Frontier.Nine.left_trace`](Frontier/NineBank.lean#L83) | NineBank line 83 | lemma |
| [`C24.Frontier.Nine.right_trace`](Frontier/NineBank.lean#L84) | NineBank line 84 | lemma |
| [`C24.Frontier.Nine.bank_unit`](Frontier/NineBank.lean#L86) | NineBank line 86 | lemma |
| [`C24.Frontier.Nine.moment`](Frontier/NineBank.lean#L92) | NineBank line 92 | lemma |
| [`C24.Frontier.Nine.pre_valid`](Frontier/NineReadout.lean#L14) | NineReadout line 14 | lemma |
| [`C24.Frontier.Nine.basis_ket`](Frontier/NineReadout.lean#L21) | NineReadout line 21 | lemma |
| [`C24.Frontier.Nine.left_pre`](Frontier/NineReadout.lean#L26) | NineReadout line 26 | lemma |
| [`C24.Frontier.Nine.top_valid`](Frontier/NineReadout.lean#L37) | NineReadout line 37 | lemma |
| [`C24.Frontier.Nine.top_ev`](Frontier/NineReadout.lean#L40) | NineReadout line 40 | lemma |
| [`C24.Frontier.Nine.middle_valid`](Frontier/NineReadout.lean#L54) | NineReadout line 54 | lemma |
| [`C24.Frontier.Nine.middle_ev`](Frontier/NineReadout.lean#L57) | NineReadout line 57 | lemma |
| [`C24.Frontier.Nine.bottom_valid`](Frontier/NineReadout.lean#L74) | NineReadout line 74 | lemma |
| [`C24.Frontier.Nine.bottom_ev`](Frontier/NineReadout.lean#L77) | NineReadout line 77 | lemma |
| [`C24.Frontier.Nine.exact_reads`](Frontier/NineReadout.lean#L82) | NineReadout line 82 | lemma |
| [`C24.Frontier.Nine.sharp`](Frontier/NineReadout.lean#L103) | NineReadout line 103 | lemma |
| [`C24.Frontier.Nine.embed_mul`](Frontier/NineDual.lean#L18) | NineDual line 18 | lemma |
| [`C24.Frontier.Nine.embed_psd`](Frontier/NineDual.lean#L22) | NineDual line 22 | lemma |
| [`C24.Frontier.Nine.sector_trace`](Frontier/NineDual.lean#L26) | NineDual line 26 | lemma |
| [`C24.Frontier.Nine.average`](Frontier/NineDual.lean#L33) | NineDual line 33 | lemma |
| [`C24.Frontier.Nine.difference`](Frontier/NineDual.lean#L45) | NineDual line 45 | lemma |
| [`C24.Frontier.Nine.raw_eq`](Frontier/NineDual.lean#L57) | NineDual line 57 | lemma |
| [`C24.Frontier.Nine.raw_square`](Frontier/NineDual.lean#L60) | NineDual line 60 | lemma |
| [`C24.Frontier.Nine.dual_identity`](Frontier/NineDual.lean#L64) | NineDual line 64 | lemma |
| [`C24.Frontier.Nine.raw_le`](Frontier/NineDual.lean#L67) | NineDual line 67 | lemma |
| [`C24.Frontier.Nine.raw_sum`](Frontier/NineDual.lean#L83) | NineDual line 83 | lemma |
| [`C24.Frontier.Nine.hard`](Frontier/NineDual.lean#L102) | NineDual line 102 | lemma |
| [`C24.Frontier.Nine.gaussian_exact`](Frontier/NineFiller.lean#L14) | NineFiller line 14 | lemma |
| [`C24.Frontier.Nine.qubit_pure`](Frontier/NineFiller.lean#L21) | NineFiller line 21 | lemma |
| [`C24.Frontier.Nine.qubit_bias`](Frontier/NineFiller.lean#L26) | NineFiller line 26 | lemma |
| [`C24.Frontier.Nine.qubit_sharp`](Frontier/NineFiller.lean#L31) | NineFiller line 31 | lemma |
| [`C24.Frontier.Nine.fill_sharp`](Frontier/NineFiller.lean#L42) | NineFiller line 42 | lemma |
| [`C24.Frontier.Nine.budget`](Frontier/Nine.lean#L13) | Nine line 13 | lemma |
| [`C24.Frontier.Nine.inclusion_iso`](Frontier/Nine.lean#L17) | Nine line 17 | lemma |
| [`C24.Frontier.Nine.full_dual_identity`](Frontier/Nine.lean#L19) | Nine line 19 | lemma |
| [`C24.Frontier.Nine.complete_code`](Frontier/Nine.lean#L30) | Nine line 30 | lemma |
| [`C24.pure_projective_9_6_p34`](Frontier/Nine.lean#L41) | Nine line 41 | theorem |
| [`C24.not_purePointwiseConjectureAt_9_6_p34`](Frontier/Nine.lean#L56) | Nine line 56 | theorem |
| [`C24.not_pointwiseConjectureAt_9_6_p34`](Frontier/Nine.lean#L60) | Nine line 60 | theorem |
| [`C24.square_word_test`](Frontier/Threshold.lean#L10) | Threshold line 10 | lemma |
| [`C24.universal_sqrt_bias`](Frontier/Threshold.lean#L31) | Threshold line 31 | theorem |
| [`C24.pointwiseConjectureAt_sqrt`](Frontier/Threshold.lean#L45) | Threshold line 45 | theorem |
| [`C24.pointwiseConjectureAt_four_or_less`](Frontier/Threshold.lean#L54) | Threshold line 54 | theorem |
| [`C24.Frontier.Sep.patch`](Frontier/Five.lean#L14) | Five line 14 | lemma |
| [`C24.Frontier.Five.inj`](Frontier/Five.lean#L50) | Five line 50 | lemma |
| [`C24.Frontier.Five.sep`](Frontier/Five.lean#L61) | Five line 61 | lemma |
| [`C24.Frontier.Five.cap`](Frontier/Five.lean#L77) | Five line 77 | lemma |
| [`C24.mixed_5_4_p34`](Frontier/Five.lean#L103) | Five line 103 | theorem |
| [`C24.not_pointwiseConjectureAt_5_4_p34`](Frontier/Five.lean#L118) | Five line 118 | theorem |
| [`C24.min_failing_n_at_three_quarters_eq_five`](Frontier/Five.lean#L122) | Five line 122 | theorem |
| [`C24.min_failing_n_isLeast`](Frontier/Extrema.lean#L10) | Extrema line 10 | theorem |
| [`C24.min_failing_n_at_three_quarters_isLeast`](Frontier/Extrema.lean#L20) | Extrema line 20 | theorem |
| [`C24.worstError_five_exact`](Frontier/Extrema.lean#L27) | Extrema line 27 | theorem |

## The direct bit bound

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.minimax_pairs`](Frontier/PairPrior.lean#L23) | PairPrior line 23 | lemma |
| [`C24.Frontier.from_dilation`](Frontier/PairPrior.lean#L36) | PairPrior line 36 | lemma |
| [`C24.Frontier.Bridge.pos`](Frontier/Bridge.lean#L14) | Bridge line 14 | lemma |
| [`C24.Frontier.Bridge.swap`](Frontier/Bridge.lean#L18) | Bridge line 18 | lemma |
| [`C24.Frontier.Bridge.sub`](Frontier/Bridge.lean#L24) | Bridge line 24 | lemma |
| [`C24.Frontier.Bridge.add`](Frontier/Bridge.lean#L28) | Bridge line 28 | lemma |
| [`C24.Frontier.Bridge.first_mono`](Frontier/Bridge.lean#L31) | Bridge line 31 | lemma |
| [`C24.Frontier.Bridge.last_mono`](Frontier/Bridge.lean#L36) | Bridge line 36 | lemma |
| [`C24.Frontier.Bridge.herm`](Frontier/Bridge.lean#L42) | Bridge line 42 | lemma |
| [`C24.Frontier.Bridge.symm`](Frontier/Bridge.lean#L46) | Bridge line 46 | lemma |
| [`C24.Frontier.Bridge.tau_pos`](Frontier/Bridge.lean#L48) | Bridge line 48 | lemma |
| [`C24.Frontier.Bridge.tau_add`](Frontier/Bridge.lean#L52) | Bridge line 52 | lemma |
| [`C24.Frontier.Bridge.tau_add'`](Frontier/Bridge.lean#L56) | Bridge line 56 | lemma |
| [`C24.Frontier.Bridge.tau_sub`](Frontier/Bridge.lean#L60) | Bridge line 60 | lemma |
| [`C24.Frontier.Bridge.tau_sub'`](Frontier/Bridge.lean#L64) | Bridge line 64 | lemma |
| [`C24.Frontier.Bridge.tau_square`](Frontier/Bridge.lean#L67) | Bridge line 67 | lemma |
| [`C24.Frontier.Bridge.phi_pair`](Frontier/Bridge.lean#L71) | Bridge line 71 | lemma |
| [`C24.Frontier.Bridge.phi_weight`](Frontier/Bridge.lean#L78) | Bridge line 78 | lemma |
| [`C24.Frontier.Bridge.off_diag`](Frontier/Bridge.lean#L86) | Bridge line 86 | lemma |
| [`C24.Frontier.Bridge.comm`](Frontier/Bridge.lean#L95) | Bridge line 95 | lemma |
| [`C24.Frontier.Bridge.project`](Frontier/Bridge.lean#L103) | Bridge line 103 | lemma |
| [`C24.Frontier.Bridge.bridge`](Frontier/Bridge.lean#L110) | Bridge line 110 | lemma |
| [`C24.Frontier.Bridge.split_bound`](Frontier/Subensemble.lean#L14) | Subensemble line 14 | lemma |
| [`C24.Frontier.Bridge.part_pos`](Frontier/PairLoss.lean#L16) | PairLoss line 16 | lemma |
| [`C24.Frontier.Bridge.part_sub`](Frontier/PairLoss.lean#L24) | PairLoss line 24 | lemma |
| [`C24.Frontier.Bridge.all_part`](Frontier/PairLoss.lean#L36) | PairLoss line 36 | lemma |
| [`C24.Frontier.Bridge.err_eq`](Frontier/PairLoss.lean#L44) | PairLoss line 44 | lemma |
| [`C24.Frontier.Bridge.err_send`](Frontier/PairLoss.lean#L49) | PairLoss line 49 | lemma |
| [`C24.Frontier.Bridge.trace_part`](Frontier/PairLoss.lean#L59) | PairLoss line 59 | lemma |
| [`C24.Frontier.Bridge.loss_part`](Frontier/PairLoss.lean#L70) | PairLoss line 70 | lemma |
| [`C24.Frontier.Bridge.loss_one`](Frontier/PairLoss.lean#L79) | PairLoss line 79 | lemma |
| [`C24.Frontier.Bridge.loss_all`](Frontier/PairLoss.lean#L85) | PairLoss line 85 | lemma |
| [`C24.Frontier.Bridge.sharp`](Frontier/DirectBit.lean#L15) | DirectBit line 15 | lemma |
| [`C24.Frontier.Bridge.selected`](Frontier/DirectBit.lean#L26) | DirectBit line 26 | lemma |
| [`C24.Frontier.Bridge.collect`](Frontier/DirectBit.lean#L56) | DirectBit line 56 | lemma |
| [`C24.direct_bit_error_upper_bound`](Frontier/DirectBit.lean#L87) | DirectBit line 87 | theorem |

## Variance, optimality of the coefficient and the quadratic filter

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.comm_square`](Frontier/Variance.lean#L14) | Variance line 14 | lemma |
| [`C24.Frontier.comm_pos`](Frontier/Variance.lean#L31) | Variance line 31 | lemma |
| [`C24.Frontier.crossed`](Frontier/Variance.lean#L39) | Variance line 39 | lemma |
| [`C24.Frontier.mixed_square`](Frontier/Variance.lean#L42) | Variance line 42 | lemma |
| [`C24.Frontier.contract_cost`](Frontier/Variance.lean#L49) | Variance line 49 | lemma |
| [`C24.sharp_pgm_variance`](Frontier/Variance.lean#L60) | Variance line 60 | theorem |
| [`C24.Reflections.pgm_energy`](Frontier/Variance.lean#L74) | Variance line 74 | lemma |
| [`C24.Frontier.inverse_exists`](Frontier/BinaryVariance.lean#L19) | BinaryVariance line 19 | lemma |
| [`C24.Frontier.contraction`](Frontier/BinaryVariance.lean#L37) | BinaryVariance line 37 | lemma |
| [`C24.Frontier.signed_pgm`](Frontier/BinaryVariance.lean#L46) | BinaryVariance line 46 | lemma |
| [`C24.sharp_pgm_binary_variance`](Frontier/BinaryVariance.lean#L92) | BinaryVariance line 92 | theorem |
| [`C24.binary_contraction`](Frontier/WeightedVariance.lean#L11) | WeightedVariance line 11 | lemma |
| [`C24.sharp_pgm_weighted_variance`](Frontier/WeightedVariance.lean#L26) | WeightedVariance line 26 | theorem |
| [`C24.Frontier.SharpFamily.diag_pos`](Frontier/SharpFamily.lean#L16) | SharpFamily line 16 | lemma |
| [`C24.Frontier.SharpFamily.diag_trace`](Frontier/SharpFamily.lean#L21) | SharpFamily line 21 | lemma |
| [`C24.Frontier.SharpFamily.diag_inv`](Frontier/SharpFamily.lean#L25) | SharpFamily line 25 | lemma |
| [`C24.Frontier.SharpFamily.axis_facts`](Frontier/SharpFamily.lean#L30) | SharpFamily line 30 | lemma |
| [`C24.Frontier.SharpFamily.moment`](Frontier/SharpFamily.lean#L54) | SharpFamily line 54 | lemma |
| [`C24.Frontier.SharpFamily.energy`](Frontier/SharpFamily.lean#L61) | SharpFamily line 61 | lemma |
| [`C24.Frontier.SharpFamily.family`](Frontier/SharpFamily.lean#L68) | SharpFamily line 68 | lemma |
| [`C24.Frontier.SharpFamily.parameters`](Frontier/SharpConstant.lean#L14) | SharpConstant line 14 | lemma |
| [`C24.sharp_pgm_variance_examples`](Frontier/SharpConstant.lean#L50) | SharpConstant line 50 | theorem |
| [`C24.sharp_pgm_variance_constant`](Frontier/SharpConstant.lean#L65) | SharpConstant line 65 | theorem |
| [`C24.Frontier.SharpFamily.blocks_mul`](Frontier/BalancedVariance.lean#L15) | BalancedVariance line 15 | lemma |
| [`C24.Frontier.SharpFamily.blocks_sub`](Frontier/BalancedVariance.lean#L18) | BalancedVariance line 18 | lemma |
| [`C24.Frontier.SharpFamily.blocks_tr`](Frontier/BalancedVariance.lean#L21) | BalancedVariance line 21 | lemma |
| [`C24.Frontier.SharpFamily.reflected`](Frontier/BalancedVariance.lean#L24) | BalancedVariance line 24 | lemma |
| [`C24.Frontier.SharpFamily.duplicate`](Frontier/BalancedVariance.lean#L36) | BalancedVariance line 36 | lemma |
| [`C24.sharp_pgm_balanced_examples`](Frontier/BalancedVariance.lean#L88) | BalancedVariance line 88 | theorem |
| [`C24.Frontier.tangent`](Frontier/Tangent.lean#L11) | Tangent line 11 | lemma |
| [`C24.Frontier.sharpFilter_exists`](Frontier/Tangent.lean#L26) | Tangent line 26 | lemma |
| [`C24.Frontier.SharpFilter.ev`](Frontier/Tangent.lean#L76) | Tangent line 76 | lemma |
| [`C24.Reflections.filtered`](Frontier/SharpFilter.lean#L15) | SharpFilter line 15 | lemma |
| [`C24.Frontier.parameters`](Frontier/SharpFilter.lean#L66) | SharpFilter line 66 | lemma |
| [`C24.sharp_pgm_variance_and_quadratic_filter`](Frontier/SharpFilter.lean#L83) | SharpFilter line 83 | theorem |
| [`C24.ratio_three_global_sandwich`](Frontier/Ratio.lean#L7) | Ratio line 7 | theorem |
| [`C24.ratio_three_equality`](Frontier/Ratio.lean#L18) | Ratio line 18 | theorem |

## Simplex mixing, finite slopes and asymptotic bounds

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.Simplex.dim_one`](Frontier/Simplex.lean#L18) | Simplex line 18 | lemma |
| [`C24.Frontier.Simplex.dim_pos`](Frontier/Simplex.lean#L23) | Simplex line 23 | lemma |
| [`C24.Frontier.Simplex.beta_pos`](Frontier/Simplex.lean#L25) | Simplex line 25 | lemma |
| [`C24.Frontier.Simplex.value`](Frontier/Simplex.lean#L56) | Simplex line 56 | lemma |
| [`C24.Frontier.Simplex.kpos`](Frontier/Simplex.lean#L68) | Simplex line 68 | lemma |
| [`C24.Frontier.Simplex.lpos`](Frontier/Simplex.lean#L74) | Simplex line 74 | lemma |
| [`C24.Frontier.Simplex.u_self`](Frontier/Simplex.lean#L79) | Simplex line 79 | lemma |
| [`C24.Frontier.Simplex.u_v`](Frontier/Simplex.lean#L85) | Simplex line 85 | lemma |
| [`C24.Frontier.Simplex.v_u`](Frontier/Simplex.lean#L89) | Simplex line 89 | lemma |
| [`C24.Frontier.Simplex.v_v`](Frontier/Simplex.lean#L92) | Simplex line 92 | lemma |
| [`C24.Frontier.Simplex.v_self`](Frontier/Simplex.lean#L100) | Simplex line 100 | lemma |
| [`C24.Frontier.Simplex.v_sum`](Frontier/Simplex.lean#L102) | Simplex line 102 | lemma |
| [`C24.Frontier.Simplex.t_u`](Frontier/Simplex.lean#L107) | Simplex line 107 | lemma |
| [`C24.Frontier.Simplex.t_v`](Frontier/Simplex.lean#L110) | Simplex line 110 | lemma |
| [`C24.Frontier.Simplex.t_self`](Frontier/Simplex.lean#L116) | Simplex line 116 | lemma |
| [`C24.Frontier.Simplex.hard`](Frontier/Simplex.lean#L127) | Simplex line 127 | lemma |
| [`C24.Frontier.Simplex.endpoint`](Frontier/Simplex.lean#L163) | Simplex line 163 | theorem |
| [`C24.mix_perfect_endpoint`](Frontier/Slope.lean#L12) | Slope line 12 | theorem |
| [`C24.fixed_n_slope_lower_bound`](Frontier/Slope.lean#L55) | Slope line 55 | theorem |
| [`C24.high_failure`](Frontier/Slope.lean#L69) | Slope line 69 | lemma |
| [`C24.high_disproof_3`](Frontier/Slope.lean#L84) | Slope line 84 | theorem |
| [`C24.high_disproof_4`](Frontier/Slope.lean#L89) | Slope line 89 | theorem |
| [`C24.Frontier.Noise.best_measurement`](Frontier/WorstCase.lean#L21) | WorstCase line 21 | lemma |
| [`C24.Frontier.Noise.nonempty`](Frontier/WorstCase.lean#L45) | WorstCase line 45 | lemma |
| [`C24.Frontier.Noise.fair_bound`](Frontier/WorstCase.lean#L53) | WorstCase line 53 | lemma |
| [`C24.Frontier.Noise.bounded`](Frontier/WorstCase.lean#L60) | WorstCase line 60 | lemma |
| [`C24.Frontier.Noise.lower`](Frontier/WorstCase.lean#L63) | WorstCase line 63 | lemma |
| [`C24.Frontier.Noise.range`](Frontier/WorstCase.lean#L65) | WorstCase line 65 | lemma |
| [`C24.worstError_le_iff`](Frontier/WorstCase.lean#L71) | WorstCase line 71 | theorem |
| [`C24.worstError_direct`](Frontier/WorstCase.lean#L85) | WorstCase line 85 | theorem |
| [`C24.worstError_mono`](Frontier/WorstCase.lean#L95) | WorstCase line 95 | theorem |
| [`C24.errorObstruction.mix`](Frontier/MixedScale.lean#L12) | MixedScale line 12 | lemma |
| [`C24.worstError_ratio_antitone`](Frontier/MixedScale.lean#L51) | MixedScale line 51 | theorem |
| [`C24.worstError_lipschitz`](Frontier/MixedScale.lean#L59) | MixedScale line 59 | theorem |
| [`C24.Frontier.Noise.slopes_nonempty`](Frontier/LimitingSlope.lean#L16) | LimitingSlope line 16 | lemma |
| [`C24.Frontier.Noise.quotient_bound`](Frontier/LimitingSlope.lean#L20) | LimitingSlope line 20 | lemma |
| [`C24.Frontier.Noise.le_slope`](Frontier/LimitingSlope.lean#L26) | LimitingSlope line 26 | lemma |
| [`C24.Frontier.Noise.simplex_lower`](Frontier/LimitingSlope.lean#L30) | LimitingSlope line 30 | lemma |
| [`C24.fixed_n_slope_limit`](Frontier/LimitingSlope.lean#L45) | LimitingSlope line 45 | theorem |
| [`C24.fixed_n_slope_sandwich`](Frontier/LimitingSlope.lean#L58) | LimitingSlope line 58 | theorem |
| [`C24.fixed_small_slopes`](Frontier/LimitingSlope.lean#L64) | LimitingSlope line 64 | theorem |
| [`C24.Frontier.Noise.limit_bounds`](Frontier/Asymptotics.lean#L12) | Asymptotics line 12 | lemma |
| [`C24.Frontier.Noise.direct_coefficient`](Frontier/Asymptotics.lean#L25) | Asymptotics line 25 | lemma |
| [`C24.Frontier.Noise.inv_length`](Frontier/Asymptotics.lean#L34) | Asymptotics line 34 | lemma |
| [`C24.Frontier.Noise.overhead_limit`](Frontier/Asymptotics.lean#L37) | Asymptotics line 37 | lemma |
| [`C24.Frontier.Noise.lower_coeff`](Frontier/Asymptotics.lean#L44) | Asymptotics line 44 | lemma |
| [`C24.Frontier.Noise.scaled_tends_zero`](Frontier/Asymptotics.lean#L54) | Asymptotics line 54 | lemma |
| [`C24.Frontier.Noise.eventually_valid`](Frontier/Asymptotics.lean#L58) | Asymptotics line 58 | lemma |
| [`C24.Frontier.Noise.scaled_upper`](Frontier/Asymptotics.lean#L64) | Asymptotics line 64 | lemma |
| [`C24.fixed_n_slope_asymptotics`](Frontier/Asymptotics.lean#L74) | Asymptotics line 74 | theorem |
| [`C24.direct_bit_error_scaling`](Frontier/Asymptotics.lean#L87) | Asymptotics line 87 | theorem |
| [`C24.Frontier.Noise.scaled_filter`](Frontier/ScalingFilter.lean#L17) | ScalingFilter line 17 | lemma |
| [`C24.Frontier.Noise.filter_limit`](Frontier/ScalingFilter.lean#L31) | ScalingFilter line 31 | lemma |
| [`C24.quadratic_filter_scaling`](Frontier/ScalingFilter.lean#L43) | ScalingFilter line 43 | theorem |
| [`C24.ratio_three_asymptotic`](Frontier/ScalingFilter.lean#L57) | ScalingFilter line 57 | theorem |

## Mixed two-qubit bounds

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.Two.diag_alt`](Frontier/Diamond.lean#L21) | Diamond line 21 | lemma |
| [`C24.Frontier.Two.anti_alt`](Frontier/Diamond.lean#L28) | Diamond line 28 | lemma |
| [`C24.Frontier.Two.trace_bound`](Frontier/Diamond.lean#L34) | Diamond line 34 | lemma |
| [`C24.Frontier.Two.mass`](Frontier/Diamond.lean#L43) | Diamond line 43 | lemma |
| [`C24.Frontier.Two.diag_z`](Frontier/Diamond.lean#L47) | Diamond line 47 | lemma |
| [`C24.Frontier.Two.diamond`](Frontier/Diamond.lean#L55) | Diamond line 55 | lemma |
| [`C24.Frontier.Two.tilt_diff`](Frontier/Diamond.lean#L65) | Diamond line 65 | lemma |
| [`C24.Frontier.Two.tilt_sum`](Frontier/Diamond.lean#L69) | Diamond line 69 | lemma |
| [`C24.Frontier.Two.tilt_dual`](Frontier/Diamond.lean#L73) | Diamond line 73 | lemma |
| [`C24.Frontier.Two.z_dual`](Frontier/Diamond.lean#L91) | Diamond line 91 | lemma |
| [`C24.Frontier.Two.swing_sq`](Frontier/TwoBlock.lean#L17) | TwoBlock line 17 | lemma |
| [`C24.Frontier.Two.separate`](Frontier/TwoBlock.lean#L20) | TwoBlock line 20 | lemma |
| [`C24.Frontier.Two.aligned`](Frontier/TwoBlock.lean#L47) | TwoBlock line 47 | lemma |
| [`C24.Frontier.Two.opposite`](Frontier/TwoBlock.lean#L61) | TwoBlock line 61 | lemma |
| [`C24.Frontier.Two.first_bound`](Frontier/TwoBlock.lean#L75) | TwoBlock line 75 | lemma |
| [`C24.Frontier.Two.second_bound`](Frontier/TwoBlock.lean#L86) | TwoBlock line 86 | lemma |
| [`C24.Frontier.Two.fit`](Frontier/TwoCurves.lean#L21) | TwoCurves line 21 | lemma |
| [`C24.Frontier.Two.first`](Frontier/TwoCurves.lean#L29) | TwoCurves line 29 | lemma |
| [`C24.Frontier.Two.angle_data`](Frontier/TwoCurves.lean#L54) | TwoCurves line 54 | lemma |
| [`C24.Frontier.Two.attained`](Frontier/TwoCurves.lean#L63) | TwoCurves line 63 | lemma |
| [`C24.Frontier.Two.tilted`](Frontier/TwoCurves.lean#L79) | TwoCurves line 79 | lemma |
| [`C24.n2_two_qubit_mixed_bounds`](Frontier/TwoCurves.lean#L125) | TwoCurves line 125 | theorem |
| [`C24.Frontier.Two.slope_limit`](Frontier/MixedSlope.lean#L19) | MixedSlope line 19 | lemma |
| [`C24.Frontier.Two.slope_identity`](Frontier/MixedSlope.lean#L26) | MixedSlope line 26 | lemma |
| [`C24.Frontier.Two.near_zero`](Frontier/MixedSlope.lean#L63) | MixedSlope line 63 | lemma |
| [`C24.n2_two_qubit_mixed_slope`](Frontier/MixedSlope.lean#L74) | MixedSlope line 74 | theorem |

## Scalar allocation and the uniform pure-state estimate

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.Allocation.combine_mem`](Frontier/Capacity.lean#L13) | Capacity line 13 | lemma |
| [`C24.Frontier.Allocation.room_sq`](Frontier/Capacity.lean#L18) | Capacity line 18 | lemma |
| [`C24.Frontier.Allocation.space_sq`](Frontier/Capacity.lean#L21) | Capacity line 21 | lemma |
| [`C24.Frontier.Allocation.room_bounds`](Frontier/Capacity.lean#L24) | Capacity line 24 | lemma |
| [`C24.Frontier.Allocation.no_loss`](Frontier/Capacity.lean#L33) | Capacity line 33 | lemma |
| [`C24.Frontier.Allocation.gain`](Frontier/Capacity.lean#L41) | Capacity line 41 | lemma |
| [`C24.Frontier.Allocation.discriminant`](Frontier/Capacity.lean#L48) | Capacity line 48 | lemma |
| [`C24.Frontier.Allocation.loss`](Frontier/Capacity.lean#L52) | Capacity line 52 | lemma |
| [`C24.Frontier.Allocation.compensated`](Frontier/Capacity.lean#L59) | Capacity line 59 | lemma |
| [`C24.Frontier.Allocation.adj_wrong`](Frontier/SquareBits.lean#L18) | SquareBits line 18 | lemma |
| [`C24.Frontier.Allocation.opp_wrong`](Frontier/SquareBits.lean#L19) | SquareBits line 19 | lemma |
| [`C24.Frontier.Allocation.adj_twice`](Frontier/SquareBits.lean#L20) | SquareBits line 20 | lemma |
| [`C24.Frontier.Allocation.opp_twice`](Frontier/SquareBits.lean#L21) | SquareBits line 21 | lemma |
| [`C24.Frontier.Allocation.adj_ne`](Frontier/SquareBits.lean#L22) | SquareBits line 22 | lemma |
| [`C24.Frontier.Allocation.opp_ne`](Frontier/SquareBits.lean#L23) | SquareBits line 23 | lemma |
| [`C24.Frontier.Allocation.adj_opp`](Frontier/SquareBits.lean#L24) | SquareBits line 24 | lemma |
| [`C24.Frontier.Allocation.errors`](Frontier/SquareBits.lean#L25) | SquareBits line 25 | lemma |
| [`C24.Frontier.Allocation.other_cases`](Frontier/SquareBits.lean#L26) | SquareBits line 26 | lemma |
| [`C24.Frontier.Allocation.wrong_sum`](Frontier/SquareBits.lean#L28) | SquareBits line 28 | lemma |
| [`C24.Frontier.Allocation.choose`](Frontier/SquareBits.lean#L37) | SquareBits line 37 | lemma |
| [`C24.Frontier.Allocation.two_fifths`](Frontier/SquareBits.lean#L53) | SquareBits line 53 | theorem |
| [`C24.Frontier.Allocation.share_sum`](Frontier/Allocation.lean#L19) | Allocation line 19 | lemma |
| [`C24.Frontier.Allocation.share_pos`](Frontier/Allocation.lean#L29) | Allocation line 29 | lemma |
| [`C24.Frontier.Allocation.share_le`](Frontier/Allocation.lean#L36) | Allocation line 36 | lemma |
| [`C24.Frontier.Allocation.Joint.le`](Frontier/Allocation.lean#L54) | Allocation line 54 | lemma |
| [`C24.Frontier.Allocation.Joint.self`](Frontier/Allocation.lean#L57) | Allocation line 57 | lemma |
| [`C24.Frontier.Allocation.allocate`](Frontier/Allocation.lean#L60) | Allocation line 60 | theorem |
| [`C24.Frontier.PurePair.conj_norm`](Frontier/GramEffects.lean#L13) | GramEffects line 13 | lemma |
| [`C24.Frontier.PurePair.psd_cs`](Frontier/GramEffects.lean#L17) | GramEffects line 17 | lemma |
| [`C24.Frontier.PurePair.ket_expect`](Frontier/GramEffects.lean#L28) | GramEffects line 28 | lemma |
| [`C24.Frontier.PurePair.ket_norm`](Frontier/GramEffects.lean#L37) | GramEffects line 37 | lemma |
| [`C24.Frontier.PurePair.bessel_form`](Frontier/GramEffects.lean#L43) | GramEffects line 43 | lemma |
| [`C24.Frontier.PurePair.bessel_pair`](Frontier/GramEffects.lean#L68) | GramEffects line 68 | lemma |
| [`C24.Frontier.PurePair.inputs`](Frontier/PureGram.lean#L19) | PureGram line 19 | lemma |
| [`C24.Frontier.PurePair.Input.gram`](Frontier/PureGram.lean#L36) | PureGram line 36 | lemma |
| [`C24.Frontier.PurePair.Data.comp`](Frontier/PureGram.lean#L57) | PureGram line 57 | lemma |
| [`C24.Frontier.PurePair.Data.wrong`](Frontier/PureGram.lean#L61) | PureGram line 61 | lemma |
| [`C24.Frontier.PurePair.Data.bound`](Frontier/PureGram.lean#L67) | PureGram line 67 | lemma |
| [`C24.Frontier.PurePair.Data.cover`](Frontier/PureGram.lean#L77) | PureGram line 77 | lemma |
| [`C24.Frontier.PurePair.Data.overlap`](Frontier/PureGram.lean#L84) | PureGram line 84 | lemma |
| [`C24.Frontier.PurePair.Data.two_errors`](Frontier/PureGram.lean#L92) | PureGram line 92 | lemma |
| [`C24.Frontier.PurePair.scale_pos`](Frontier/GramSplit.lean#L13) | GramSplit line 13 | lemma |
| [`C24.Frontier.PurePair.scale_bound`](Frontier/GramSplit.lean#L15) | GramSplit line 15 | lemma |
| [`C24.Frontier.PurePair.op_bound`](Frontier/GramSplit.lean#L19) | GramSplit line 19 | lemma |
| [`C24.Frontier.PurePair.Data.split`](Frontier/GramSplit.lean#L29) | GramSplit line 29 | lemma |
| [`C24.Frontier.PurePair.norm_half`](Frontier/Cayley.lean#L12) | Cayley line 12 | lemma |
| [`C24.Frontier.PurePair.unitary_norm`](Frontier/Cayley.lean#L16) | Cayley line 16 | lemma |
| [`C24.Frontier.PurePair.cayley`](Frontier/Cayley.lean#L21) | Cayley line 21 | lemma |
| [`C24.Frontier.PurePair.sqrt_norm`](Frontier/Cayley.lean#L69) | Cayley line 69 | lemma |
| [`C24.Frontier.PurePair.sqrt_error`](Frontier/Cayley.lean#L85) | Cayley line 85 | lemma |
| [`C24.Frontier.PurePair.correct`](Frontier/Amplitude.lean#L11) | Amplitude line 11 | lemma |
| [`C24.Frontier.PurePair.normalized_frame`](Frontier/Amplitude.lean#L56) | Amplitude line 56 | lemma |
| [`C24.Frontier.PurePair.amplitude`](Frontier/Amplitude.lean#L65) | Amplitude line 65 | lemma |
| [`C24.Frontier.PurePair.read_pvm`](Frontier/FrameReadout.lean#L16) | FrameReadout line 16 | lemma |
| [`C24.Frontier.PurePair.read_prob`](Frontier/FrameReadout.lean#L55) | FrameReadout line 55 | lemma |
| [`C24.Frontier.PurePair.read_error`](Frontier/FrameReadout.lean#L68) | FrameReadout line 68 | lemma |
| [`C24.Frontier.PurePair.word_pvm`](Frontier/FrameReadout.lean#L77) | FrameReadout line 77 | lemma |
| [`C24.Frontier.PurePair.entry_bound`](Frontier/PureFinite.lean#L15) | PureFinite line 15 | lemma |
| [`C24.Frontier.PurePair.finite`](Frontier/PureFinite.lean#L27) | PureFinite line 27 | lemma |
| [`C24.Frontier.PurePair.coefficient_limit`](Frontier/PureFinite.lean#L48) | PureFinite line 48 | lemma |
| [`C24.Frontier.PurePair.tiny`](Frontier/PureFinite.lean#L53) | PureFinite line 53 | lemma |
| [`C24.n2_pure_finite_bound`](Frontier/PureFinite.lean#L71) | PureFinite line 71 | theorem |

## Rank, memory and the two Jordan planes

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.PurePair.trace_rank`](Frontier/RankTrace.lean#L13) | RankTrace line 13 | lemma |
| [`C24.Frontier.PurePair.zero_of_trace`](Frontier/RankTrace.lean#L23) | RankTrace line 23 | lemma |
| [`C24.Frontier.PurePair.complement`](Frontier/RankTrace.lean#L30) | RankTrace line 30 | lemma |
| [`C24.Frontier.PurePair.trace_compress`](Frontier/RankTrace.lean#L36) | RankTrace line 36 | lemma |
| [`C24.Frontier.PurePair.plane_lower`](Frontier/RankTrace.lean#L43) | RankTrace line 43 | lemma |
| [`C24.Frontier.PurePair.pair_trace`](Frontier/RankTrace.lean#L62) | RankTrace line 62 | lemma |
| [`C24.Frontier.PurePair.am_gm_effect`](Frontier/RankDimension.lean#L13) | RankDimension line 13 | lemma |
| [`C24.Frontier.PurePair.strict_overlap`](Frontier/RankDimension.lean#L21) | RankDimension line 21 | lemma |
| [`C24.Frontier.PurePair.pair_of_bit`](Frontier/RankDimension.lean#L32) | RankDimension line 32 | lemma |
| [`C24.Frontier.PurePair.served`](Frontier/RankDimension.lean#L35) | RankDimension line 35 | lemma |
| [`C24.Frontier.PurePair.independent`](Frontier/RankDimension.lean#L57) | RankDimension line 57 | lemma |
| [`C24.Frontier.PurePair.least_cont`](Frontier/PositivePrior.lean#L16) | PositivePrior line 16 | lemma |
| [`C24.Frontier.PurePair.supporting`](Frontier/PositivePrior.lean#L37) | PositivePrior line 37 | lemma |
| [`C24.Frontier.PurePair.near_optimal`](Frontier/PositivePrior.lean#L90) | PositivePrior line 90 | lemma |
| [`C24.Frontier.PurePair.zero_block`](Frontier/OptimalSign.lean#L11) | OptimalSign line 11 | lemma |
| [`C24.Frontier.PurePair.optimal_sign`](Frontier/OptimalSign.lean#L22) | OptimalSign line 22 | theorem |
| [`C24.Frontier.PurePair.comp_false`](Frontier/RankOptimal.lean#L23) | RankOptimal line 23 | lemma |
| [`C24.Frontier.PurePair.optimal_projective`](Frontier/RankOptimal.lean#L28) | RankOptimal line 28 | lemma |
| [`C24.Frontier.PurePair.projective_compact`](Frontier/RankOptimal.lean#L82) | RankOptimal line 82 | lemma |
| [`C24.Frontier.PurePair.projective_as_good`](Frontier/RankOptimal.lean#L91) | RankOptimal line 91 | lemma |
| [`C24.Frontier.PurePair.Reduced.input`](Frontier/RankReduction.lean#L20) | RankReduction line 20 | lemma |
| [`C24.Frontier.PurePair.sharp_rank`](Frontier/RankReduction.lean#L25) | RankReduction line 25 | lemma |
| [`C24.Frontier.PurePair.reduce`](Frontier/RankReduction.lean#L56) | RankReduction line 56 | theorem |
| [`C24.n2_rank_two_reduction`](Frontier/RankReduction.lean#L78) | RankReduction line 78 | theorem |
| [`C24.Frontier.PurePair.extend`](Frontier/Memory.lean#L14) | Memory line 14 | lemma |
| [`C24.Frontier.PurePair.error_lift`](Frontier/Memory.lean#L36) | Memory line 36 | lemma |
| [`C24.Frontier.PurePair.lift_pure`](Frontier/Memory.lean#L42) | Memory line 42 | lemma |
| [`C24.Frontier.PurePair.compress`](Frontier/Memory.lean#L54) | Memory line 54 | lemma |
| [`C24.n2_pure_memory_equivalence`](Frontier/Memory.lean#L98) | Memory line 98 | theorem |
| [`C24.Frontier.Jordan.balanced`](Frontier/JordanSpectrum.lean#L33) | JordanSpectrum line 33 | lemma |
| [`C24.Frontier.Jordan.anti_trace`](Frontier/JordanSpectrum.lean#L52) | JordanSpectrum line 52 | lemma |
| [`C24.Frontier.Jordan.last_trace`](Frontier/JordanSpectrum.lean#L63) | JordanSpectrum line 63 | lemma |
| [`C24.Frontier.Jordan.blocks`](Frontier/JordanSpectrum.lean#L70) | JordanSpectrum line 70 | lemma |
| [`C24.Frontier.Jordan.Block.axes`](Frontier/JordanRank.lean#L12) | JordanRank line 12 | lemma |
| [`C24.Frontier.Jordan.positive_axis`](Frontier/JordanRank.lean#L18) | JordanRank line 18 | lemma |
| [`C24.Frontier.Jordan.Block.rank_lower`](Frontier/JordanRank.lean#L44) | JordanRank line 44 | lemma |
| [`C24.Frontier.Jordan.exhaust`](Frontier/JordanRank.lean#L63) | JordanRank line 63 | lemma |
| [`C24.Frontier.Jordan.peak`](Frontier/JordanBlocks.lean#L13) | JordanBlocks line 13 | lemma |
| [`C24.Frontier.Jordan.decompose`](Frontier/JordanBlocks.lean#L60) | JordanBlocks line 60 | lemma |
| [`C24.Frontier.Jordan.readouts`](Frontier/JordanBlocks.lean#L77) | JordanBlocks line 77 | lemma |
| [`C24.Frontier.Jordan.rotate_mul`](Frontier/JordanBasis.lean#L11) | JordanBasis line 11 | lemma |
| [`C24.Frontier.Jordan.rotate_more`](Frontier/JordanBasis.lean#L16) | JordanBasis line 16 | lemma |
| [`C24.Frontier.Jordan.rotate_iso`](Frontier/JordanBasis.lean#L20) | JordanBasis line 20 | lemma |
| [`C24.Frontier.Jordan.axis_z`](Frontier/JordanBasis.lean#L24) | JordanBasis line 24 | lemma |
| [`C24.Frontier.Jordan.axis_x`](Frontier/JordanBasis.lean#L61) | JordanBasis line 61 | lemma |
| [`C24.Frontier.Jordan.axis_phase`](Frontier/JordanBasis.lean#L83) | JordanBasis line 83 | lemma |
| [`C24.Frontier.Jordan.canonical`](Frontier/JordanPlane.lean#L11) | JordanPlane line 11 | lemma |
| [`C24.Frontier.Jordan.compress_mul`](Frontier/JordanPlane.lean#L41) | JordanPlane line 41 | lemma |
| [`C24.Frontier.Jordan.block_plane`](Frontier/JordanPlane.lean#L53) | JordanPlane line 53 | lemma |
| [`C24.Frontier.Jordan.normal`](Frontier/Jordan.lean#L17) | Jordan line 17 | lemma |
| [`C24.Frontier.Jordan.angle_gap`](Frontier/Jordan.lean#L38) | Jordan line 38 | lemma |
| [`C24.Frontier.Jordan.planes`](Frontier/Jordan.lean#L47) | Jordan line 47 | lemma |
| [`C24.n2_pure_jordan_reduction`](Frontier/Jordan.lean#L82) | Jordan line 82 | theorem |

## Strict separation and explicit remainders

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.n2_pure_vs_mixed_strict_separation`](Frontier/Separation.lean#L10) | Separation line 10 | theorem |
| [`C24.n2_uniform_strict_gap`](Frontier/Separation.lean#L29) | Separation line 29 | theorem |
| [`C24.Frontier.Two.factor_lower`](Frontier/Remainder.lean#L10) | Remainder line 10 | lemma |
| [`C24.Frontier.Two.ratio_lower`](Frontier/Remainder.lean#L21) | Remainder line 21 | lemma |
| [`C24.Frontier.Two.slope_lower`](Frontier/Remainder.lean#L37) | Remainder line 37 | lemma |
| [`C24.Frontier.PurePair.coefficient_upper`](Frontier/Remainder.lean#L64) | Remainder line 64 | lemma |
| [`C24.n2_separation_remainders`](Frontier/Remainder.lean#L84) | Remainder line 84 | theorem |
| [`C24.n2_explicit_strict_separation`](Frontier/Remainder.lean#L107) | Remainder line 107 | theorem |
| [`C24.n2_pure_value_equivalence`](Frontier/TwoValues.lean#L15) | TwoValues line 15 | theorem |
| [`C24.n2_value_separation`](Frontier/TwoValues.lean#L22) | TwoValues line 22 | theorem |
| [`C24.n2_two_qubit_mixed_bounds_explicit`](Frontier/TwoValues.lean#L47) | TwoValues line 47 | theorem |

## Three-bit state-independent measurements

| Declaration | Source | Kind |
| --- | --- | --- |
| [`C24.Frontier.binary_involution`](Frontier/UniversalProbe.lean#L14) | UniversalProbe line 14 | lemma |
| [`C24.Frontier.universal_lower`](Frontier/UniversalProbe.lean#L29) | UniversalProbe line 29 | lemma |
| [`C24.Frontier.Three.test_sharp`](Frontier/UniversalProbe.lean#L43) | UniversalProbe line 43 | lemma |
| [`C24.Frontier.Three.edge_den`](Frontier/UniversalProbe.lean#L58) | UniversalProbe line 58 | lemma |
| [`C24.Frontier.Three.edge_ev`](Frontier/UniversalProbe.lean#L64) | UniversalProbe line 64 | lemma |
| [`C24.Frontier.Three.params`](Frontier/UniversalProbe.lean#L78) | UniversalProbe line 78 | lemma |
| [`C24.Frontier.Three.vec_sq`](Frontier/UniversalProbe.lean#L91) | UniversalProbe line 91 | lemma |
| [`C24.Frontier.Three.probe_den`](Frontier/UniversalProbe.lean#L102) | UniversalProbe line 102 | lemma |
| [`C24.Frontier.Three.probe_exact`](Frontier/UniversalProbe.lean#L107) | UniversalProbe line 107 | lemma |
| [`C24.Frontier.Three.ball_diff`](Frontier/UniversalProbe.lean#L117) | UniversalProbe line 117 | lemma |
| [`C24.Frontier.Three.signed_pair`](Frontier/UniversalFailure.lean#L11) | UniversalFailure line 11 | lemma |
| [`C24.Frontier.Three.upper`](Frontier/UniversalFailure.lean#L24) | UniversalFailure line 24 | lemma |
| [`C24.Frontier.Three.rational_probe`](Frontier/UniversalFailure.lean#L42) | UniversalFailure line 42 | lemma |
| [`C24.n3_universal_operator_failure`](Frontier/UniversalFailure.lean#L60) | UniversalFailure line 60 | theorem |
| [`C24.Frontier.extend_binary`](Frontier/OperatorForm.lean#L13) | OperatorForm line 13 | lemma |
| [`C24.Frontier.Three.classical_matrix`](Frontier/OperatorForm.lean#L34) | OperatorForm line 34 | lemma |
| [`C24.Frontier.Three.obs_matrix`](Frontier/OperatorForm.lean#L47) | OperatorForm line 47 | lemma |
| [`C24.Frontier.Three.classical_word`](Frontier/OperatorForm.lean#L52) | OperatorForm line 52 | lemma |
| [`C24.Frontier.Three.compatible`](Frontier/OperatorForm.lean#L62) | OperatorForm line 62 | lemma |
| [`C24.n3_no_state_independent_decoder`](Frontier/OperatorForm.lean#L90) | OperatorForm line 90 | theorem |
