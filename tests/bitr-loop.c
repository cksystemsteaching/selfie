// A loop that is passed as often as the input says, up to 2^64 times, so that no bound decides it.
// It is bad if a is not twice n after the loop, which it never is; make cut
uint64_t main() {
  uint64_t* x;
  uint64_t  n;
  uint64_t  a;
  uint64_t  i;

  x = malloc(sizeof(uint64_t));

  *x = 0; // touch memory

  read(0, x, 8);

  n = *x;

  a = 0;
  i = 0;

  while (i < n) {
    a = a + 2;
    i = i + 1;
  }

  if (a != 2 * n)
    return 1;
  else
    return 0;
}
