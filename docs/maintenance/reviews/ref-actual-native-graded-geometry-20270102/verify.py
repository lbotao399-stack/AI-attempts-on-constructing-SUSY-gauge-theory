from itertools import product
# Boolean incidence model diagnoses support vanish and phase sign only.
n=0
for allmask in [3,7,15]:
    subs=range(allmask+1)
    for required,H in product(subs,repeat=2):
      for cap,diet in product([0,1],repeat=2):
        for e in range(4):
          char=(-1)**(e.bit_count())
          for voice in [0,2,-3]:
            def tempo(T):return cap*diet*voice*(1+T) if (required&T)==required else 0
            def inv(T):return sum((-1)**((T^S).bit_count())*tempo(S) for S in subs if (S&T)==S)
            v=inv(H)
            if v:assert cap and diet and (required&H)==required
            phased=sum((-1)**((H^S).bit_count())*char*tempo(S) for S in subs if (S&H)==S)
            assert phased==char*v
            n+=1
print("PASS incidence/phase diagnostic cases",n)
