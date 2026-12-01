#!/bin/sh
# Checks lsv_kl_flex against the example in the PA2 spec (Fig. 1, k=3, l=2).
# Line order does not matter, so both sides are sorted before comparing.
# Run from the repository root: sh src/ext-lsv/test/run_fig1.sh
dir=src/ext-lsv/test
fail=0
check() {
  ./abc -c "read $dir/fig1.blif; strash; lsv_kl_flex $1 3 2" | grep -v -e "^ABC command line" -e "^$" | sort > /tmp/lsv_fig1_got.$$
  if sort "$2" | diff -u - /tmp/lsv_fig1_got.$$; then
    echo "PASS: lsv_kl_flex $1 3 2"
  else
    echo "FAIL: lsv_kl_flex $1 3 2"
    fail=1
  fi
  rm -f /tmp/lsv_fig1_got.$$
}
check "" "$dir/fig1_expected.txt"
check "-a" "$dir/fig1_all_expected.txt"
exit $fail
