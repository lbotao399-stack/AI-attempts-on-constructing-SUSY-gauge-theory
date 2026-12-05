console.log({exactChecks:(()=>{let ct=0; const ck=b=>{if(!b)throw Error('exact check');ct++};
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b)*(b<0n?-1n:1n);return[a/g,b/g]};
const M=([a,b],[c,d])=>F(a*c,b*d),A=([a,b],[c,d])=>F(a*d+b*c,b*d),R=([a,b],[c,d])=>F(a*d,b*c),E=([a,b],[c,d])=>a===c&&b===d,Q=([a,b],k)=>F(a**BigInt(k),b**BigInt(k)),L=x=>x.reduce(A,F(0)),N=([a,b])=>[-a,b];
const it=k=>k%2?F(0):F(1n,BigInt(k+1)*2n**BigInt(k)); const pol=[F(225,64),F(-525,8),F(945,4)],pm=k=>L(pol.map((v,j)=>M(v,it(k+2*j))));
for(let i=0;i<=4;i++)for(let j=0;j<=4-i;j++)for(let k=0;k<=4-i-j;k++)for(let l=0;l<=4-i-j-k;l++)ck(E([i,j,k,l].map(pm).reduce(M,F(1)),F(i+j+k+l===0?1:0)));
ck(E(L(pol.map(([a,b],j)=>M(F(a<0n?-a:a,b),it(2*j)))),F(191,16)));
for(const n of [18,24,36,48])for(let x=0;x<n;x++)for(let y=0;y<n;y++){const d=y-x,r=d>n/2?d-n:d< -n/2?d+n:d;ck(Math.abs(r)<=n/2&&Number.isInteger((x+r-y)/n));}
for(let n=0;n<=9;n++)for(let j=0;j<=6;j++){const d=F(n,9),l=A(d,F(1)),g=R(F(1),l),q=M(F(3),A(F(1),N(g))),b=M(F(3),M(g,g));
ck(E(R(M(l,q),F(3)),d)); ck(E(N(A(M(d,g),R(M(l,b),F(3)))),F(-1)));
const s=F(n+1,5),t=A(F(1),N(R(M(s,s),F(9)))); const a=R(M(s,L(Array.from({length:j+1},(_,k)=>Q(t,k)))),F(9));ck(E(A(R(F(1),s),N(a)),R(Q(t,j+1),s)));}
return ct;})()});
