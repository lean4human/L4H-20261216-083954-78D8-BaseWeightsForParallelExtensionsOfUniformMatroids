import Target
import GeneralKneser

theorem wishpool_solution : wishpool_target_prop := by
  intro n M ground parallel G _ w H period
  exact ParallelBases.reduction ParallelBases.generalized_aperiodic M ground parallel w H period
