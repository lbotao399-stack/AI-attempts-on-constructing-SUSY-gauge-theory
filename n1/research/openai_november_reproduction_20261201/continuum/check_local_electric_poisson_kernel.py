"""Exact coefficients of the normalized SU(2) Poisson kernel."""
n=0
den=17
for q in range(-den,den+1):
    values=[1,2*q]
    for j in range(2,108):
        values.append(2*q*values[-1]-den**2*values[-2])
    step=(1,-4*q,4*q*q+2*den**2,-4*q*den**2,den**4)
    for j in range(108):
        got=sum(step[i]*(j-i+1)*values[j-i] for i in range(min(j,4)+1))
        want=1 if j==0 else -den**2 if j==2 else 0
        assert got==want,(q,j,got)
        n+=1
print(f"{n} exact Poisson generating-coefficient checks passed")
