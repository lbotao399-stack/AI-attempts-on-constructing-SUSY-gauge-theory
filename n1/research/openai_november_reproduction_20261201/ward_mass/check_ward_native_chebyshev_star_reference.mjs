"use strict";
{
// Exact rational validation of Chebyshev star parameters; not an ambient moment replay.
const gcd=(a,b)=>{while(b){const z=a%b;a=b;b=z;}return a};
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
const lt=(a,b)=>a[0]*b[1]<a[1]*b[0], pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n));
const check=(b,s)=>{if(!b)throw Error(s);};
let term=q(5,7), lower=q(0);
for(let j=0;j<18;j++){lower=add(lower,mul(term,q(2,2*j+1)));term=mul(term,q(25,49));}
const upper=add(lower,mul(term,q(2*49,37*24)));
check(lt(q(179,100),lower),"ln 6 lower");
check(lt(upper,q(61,34)),"ln 6 upper");
check(lt(pow(q(48,5),10),pow(q(36),7)),"36^.7 > 48/5");
check(68*179-9800>2370,"Chebyshev exponent");
check(lt(mul(q(4,3),q(1,36n**19n)),q(1)),"hyperbolic argument range");
check(lt(mul(q(136),upper),q(244)),"k=243 at N36");
check(lt(mul(q(64),upper),q(115)),"k=114 plaquette reference at N36");
console.log({exactChecks:7});

}
{
// Independent exact modular replay of the first-Haar polynomial spin formula.
const P=1009n,M=x=>(x%P+P)%P;let I=0n;while(M(I*I)!==P-1n)I++;
function pw(x,n){let z=1n;while(n){if(n&1n)z=M(z*x);x=M(x*x);n>>=1n;}return z;}
const inv=x=>pw(x,P-2n), fact=n=>{let z=1n;for(let i=2n;i<=BigInt(n);i++)z=M(z*i);return z}, one=new Map([[0,1n]]);
const keys=[1,16,256,4096],term=(...a)=>new Map(keys.map((k,i)=>[k,M(BigInt(a[i]??0))]).filter(z=>z[1]));
function add(a,b){const y=new Map(a);for(const [k,x] of b)y.set(k,M((y.get(k)||0n)+x));return y;}
function mul(a,b){const y=new Map();for(const [k,x] of a)for(const [j,z]of b)y.set(k+j,M((y.get(k+j)||0n)+x*z));return y;}
function pp(a,n){let r=one;for(let i=0;i<n;i++)r=mul(r,a);return r;}
function mat(m,c,b){let w=[one];for(let k=0;k<m;k++){const u=[];const [a,b0]=b[k<c?1:0];for(let j=0;j<=w.length;j++)u[j]=add(mul(w[j]||new Map(),a),mul(w[j-1]||new Map(),b0));w=u;}return w;}
function moment(k){let z=1n,s=0;for(let j=0;j<4;j++){let d=(k>>(4*j))&15;if(d%2)return 0n;s+=d/2;for(let l=1n;l<d;l+=2n)z=M(z*l);}return M(z*inv(M(pw(2n,BigInt(s))*fact(s+1))));}
const b=[[term(1,0,0,I),term(0,I,-1)],[term(0,I,1),term(1,0,0,-I)]];
const fixtures=[[0,0,0,0],[1,0,0,0],[1,2,3,4],[-5,11,3,2],[7,-9,4,1],[6,6,6,6]],evalQ=(k,z)=>z.reduce((v,x,i)=>M(v*pw(x,BigInt((k>>(4*i))&15))),1n);
let checks=0;
for(let m=0;m<=4;m++)for(let c=0;c<=m;c++)for(const sym of mat(m,c,b))for(const z0 of fixtures){
 const z=z0.map(x=>M(BigInt(x))), z2=M(z.reduce((s,x)=>s+x*x,0n));
 let evalSym=0n;for(const [k,a] of sym)evalSym=M(evalSym+a*evalQ(k,z));
 for(let n=0;n<=8;n++){
  let actual=0n;for(const [k,a] of mul(pp(term(...z),n),sym))actual=M(actual+a*moment(k));
  let expected=0n;if(n>=m&&(n-m)%2===0){const l=(n-m)/2;expected=M(evalSym*pw(z2,BigInt(l))*fact(n)*inv(M(pw(2n,BigInt(n))*fact(l)*fact(l+m+1))));}
  if(actual!==expected)throw Error("spin Haar polynomial");
  checks++;
 }
}
console.log({checks});

}
