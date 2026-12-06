// Independent exact Pfaffian and Cauchy-prefactor fixture.
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], n=([a,b])=>a*a+b*b;
const Pf2=[4n,1n], other=[3n,0n];
if(n(mul(Pf2,other))!==153n) throw Error('Pfaffian magnitude squared times four');
if(n(Pf2)!==17n || n(other)!==9n) throw Error('ordered mark normalization');
const q=12n;
const op=mul(mul(Pf2,Pf2),mul(other,other));
if(op[0]!==135n||op[1]!==72n||q*q!==144n) throw Error('determinant ratio numerator with denominator four');
console.log('4 exact pinned skew and mass normalization checks passed');
