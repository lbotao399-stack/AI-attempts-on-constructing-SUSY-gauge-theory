const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const Q=(n,d=1n)=>{const g=gcd(n,d);return d<0n?[-n/g,-d/g]:[n/g,d/g]};
const A=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const M=(x,y)=>Q(x[0]*y[0],x[1]*y[1]);
const S=(x,y)=>A(x,[-y[0],y[1]]);
const L=(x,y)=>x[0]*y[1]<=y[0]*x[1];
const E=(x,y)=>x[0]===y[0]&&x[1]===y[1];
const pow=(x,p)=>Q(x[0]**BigInt(p),x[1]**BigInt(p));
const one=Q(1n),zero=Q(0n);
const chi=(n,m)=>{n=abs(n);if(n<=m)return one;if(n>=2n*m)return zero;const t=Q(n-m,m);
return S(A(S(one,M(Q(10n),pow(t,3))),M(Q(15n),pow(t,4))),M(Q(6n),pow(t,5)));};
let chk=0;
const ck=x=>{if(!x)throw Error("check "+chk);chk++;};
for(let m=1n;m<25n;m++)for(let n=-100n;n<=100n;n++){
 let as=zero,a=m;
 for(let j=0;j<8;j++){
 const ps=S(chi(n,2n*a),chi(n,a));
 ck(L(zero,ps)&&L(ps,one));
 if(abs(n)<=a||abs(n)>=4n*a)ck(E(ps,zero));
 as=A(as,ps);a*=2n;
 }
 ck(E(as,S(one,chi(n,m))));
 for(let k=2;k<8;k++){
  if(abs(n)<=m)continue;
  const filt=M(S(one,chi(n,m)),Q(1n,abs(n)**BigInt(k-1)));
  ck(L(filt,Q(1n,m**BigInt(k-1))));
 }
}
const fact=n=>{let x=1n;for(let j=2n;j<=n;j++)x*=j;return x;};
for(let k=0n;k<35n;k++)for(let a=0n;a<=k;a++)for(let b=0n;b<=k-a;b++){
 const c=k-a-b, multi=fact(k)/(fact(a)*fact(b)*fact(c));
 for(let g=1n;g<=4n;g++)ck(multi*(fact(a)*fact(b)*fact(c))**g<=fact(k)**g);
}
console.log(chk+" exact dyadic cutoff, support, multiplier and derivative factorial checks");
