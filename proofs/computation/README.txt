S.A.I.L. · Michael S. Moniz · Recomputing the finite results · v1.0

Run commands from this directory after extraction. Use a Linux shell,
C++17 and Python 3.10 or newer. The optional 14-case test also needs GCC
with OpenMP. The checks run offline using the standard libraries. The
recorded environment used Debian GCC and G++ 14.2.0, Python 3.12.16 and
x86-64. Each cmp should finish silently with exit status 0. Run the short
route first to compile the budgets program used in the full test.

Short route, using the supplied result tables and rerunning small controls
  g++ -std=c++17 -O3 SAIL_Roudneff_Budgets_v0_4.cpp -o budgets
  g++ -std=c++17 -O2 SAIL_Roudneff_Endpoint_Test_v0_4.cpp -o endpoints
  ./endpoints > endpoints.txt
  cmp endpoints.txt expected_endpoints.txt
  python3 -I SAIL_Roudneff_Compare_v0_4.py ./budgets > compare.txt
  cmp compare.txt expected_compare.txt

Full rerun of both high-rank implementations
  g++ -std=c++17 -O3 SAIL_Roudneff_Raw_v0_3.cpp -o raw
  ./raw > raw.csv
  ./budgets > budgets.csv
  cmp raw.csv expected_raw.csv
  cmp budgets.csv expected_budgets.csv
  python3 -I SAIL_Roudneff_Compare_v0_4.py ./budgets raw.csv budgets.csv

The primary table has a header and 80 rows. Columns constant, left, right
and other count labeled boards. Left and right denote the permitted cells
in the order on page 1. The supplementary table has two rows per size,
one per occupied score at or above the cutoff. The programs accept two
rank bounds, for example ./budgets 15 17. Both must exit normally.

Further controls
  python3 -I SAIL_Roudneff_Six_v0_3.py > actual_six.txt
  cmp actual_six.txt expected_six.txt
  python3 -I SAIL_Roudneff_Split_Circuits_v0_2.py > census.csv 2>split.txt
  cmp census.csv SAIL_Roudneff_Census_v0_2.csv
  cmp split.txt expected_split.txt

  python3 -I SAIL_Roudneff_Controls_v0_2.py > controls.txt
  cmp controls.txt expected_controls.txt

Direct signed-minor test on selected boards at ranks 13 through 17
  g++ -std=c++17 -O3 SAIL_Roudneff_Direct_v0_5.cpp -o direct
  ./direct > direct.csv
  cmp direct.csv expected_direct.csv
  python3 -I checkdirect.py

This compares the two failure flags on all sign words for each selected
board, then checks the number of qualifying words against the budget
machine. The Python step also compares the two leading scores in each
sample with the corresponding row in expected_raw.csv. Keep the budgets
source in the same directory as the direct test.

Optional direct check of board codes, supplied by Claude
  cd circuits
  gcc -O3 -fopenmp lomset.c -o lomset
  OMP_NUM_THREADS=4 python3 -I claude_theoremC_sets.py ./lomset > sets.txt
  cmp sets.txt expected_sets_03.txt
  cd ..

Use only the 14 default parameters for this fixed-size direct check.
The output is exact at and above c-delta. The full split-circuit census
uses a different method, covers 12 parameters and returns every bin.


One-cell example on the research page
  python3 -I one_cell.py > example.csv
  cmp example.csv single_cell_9_14.csv

Each active square is checked from the all-zero board by realizing
a single nonzero square as a southeast rectangle of negative entries.
Every reorientation is tested by the signed deleted-basis formula.
