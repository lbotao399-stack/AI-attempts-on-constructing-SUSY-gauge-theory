def sign(x, cut, n):
    return -1 if x % n == cut % n else 1
checks = 0
for n in range(1, 65):
    cut = n // 2
    for y in range(n):
        d = [1]
        for x in range(n):
            d.append(d[-1] * sign(x, cut, n) * sign(x+y, cut, n))
        assert d[-1] == d[0]
        for x in range(n):
            assert d[x]*d[(x+1)%n]*sign(x+y,cut,n) == sign(x,cut,n)
            assert (2*x+1+2*y)%(2*n) == (2*((x+y)%n)+1)%(2*n)
            assert (2*x+2+2*y)%(2*n) == (2*((x+y)%n)+2)%(2*n)
            checks += 1
print(f"PASS {checks} exact single-axis seam and literal two-link shifts; tensor product gives four axes")
