// Exact finite algebra fixtures (not a gauge integral).
const assert=(v,m)=>{if(!v)throw Error(m)};
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a||1n}
function q(a,b=1n){if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
function add(a,b){return q(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}
function neg(a){return [-a[0],a[1]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){return q(a[0]*b[0],a[1]*b[1])}
function inv(a){return q(a[1],a[0])}
function div(a,b){return mul(a,inv(b))}
function le(a,b){return a[0]*b[1]<=b[0]*a[1]}
function abs(a){return a[0]<0n?neg(a):a}
function pow(a,k){let t=q(1n);while(k--)t=mul(t,a);return t}
const zero=q(0n),one=q(1n),minus=q(-1n);
const Q=n=>q(BigInt(n)),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],sum=xs=>xs.reduce(add,zero),prod=xs=>xs.reduce(mul,one);
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?one:zero));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mm=(A,B)=>A.map(r=>tr(B).map(c=>sum(r.map((v,i)=>mul(v,c[i])))));
const ma=(A,B)=>A.map((r,i)=>r.map((v,j)=>add(v,B[i][j])));
const ms=(A,s)=>A.map(r=>r.map(v=>mul(s,v)));
const me=(A,B)=>A.every((r,i)=>r.every((v,j)=>eq(v,B[i][j])));
function inverse(A){let n=A.length,M=A.map((r,i)=>r.concat(I(n)[i]));for(let j=0;j<n;j++){let k=M.findIndex((r,i)=>i>=j&&!eq(r[j],zero));assert(k>=0,'singular');[M[j],M[k]]=[M[k],M[j]];let piv=M[j][j];M[j]=M[j].map(v=>div(v,piv));for(let i=0;i<n;i++)if(i!==j){let f=M[i][j];M[i]=M[i].map((v,k)=>sub(v,mul(f,M[j][k])))}}return M.map(r=>r.slice(n))}
function pf(A){let n=A.length;if(n===0)return one;let out=zero;for(let j=1;j<n;j++){let ids=Array.from({length:n},(_,i)=>i).filter(i=>i!==0&&i!==j);let z=mul(A[0][j],pf(ids.map(i=>ids.map(k=>A[i][k]))));out=add(out,j%2?z:neg(z))}return out}
let count={regularizer:0,dilation:0,wilson:0,scale:0,tree:0,wick:0,tail:0};
for(let a=1;a<=12;a++)for(let b=1;b<=12;b++){let s=q(BigInt(a),7n),d=q(BigInt(b),9n),e=div(pow(d,2),mul(s,add(pow(s,2),pow(d,2))));assert(eq(sub(inv(s),div(s,add(pow(s,2),pow(d,2)))),e),'reg diff');assert(le(e,inv(s))&&le(e,div(pow(d,2),pow(s,3))),'reg bounds');count.regularizer+=3}
for(let a=-1;a<=1;a++)for(let b=-2;b<=2;b++)for(let c=-1;c<=1;c++)for(let d=-1;d<=1;d++)for(let k=1;k<=3;k++){
let A=[[a,b],[c,d]].map(r=>r.map(Q)),t=q(BigInt(k),3n),J=[[zero,zero,A[0][0],A[0][1]],[zero,zero,A[1][0],A[1][1]],[A[0][0],A[1][0],zero,zero],[A[0][1],A[1][1],zero,zero]],S=ma(mm(J,J),ms(I(4),pow(t,2))),S0=inverse(S),Re=mm(J,S0),Im=ms(S0,t);
assert(me(ma(mm(J,Re),ms(Im,t)),I(4))&&me(diffM(mm(J,Im),ms(Re,t)),ms(I(4),zero)),'dilation resolvent');
let expected=mm(inverse(ma(mm(tr(A),A),ms(I(2),pow(t,2)))),tr(A));assert(me(Re.slice(2).map(r=>r.slice(0,2)),expected),'dilation block');count.dilation+=2}
function diffM(A,B){return ma(A,ms(B,minus))}
for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let c=0;c<=4;c++)for(let d=0;d<=4;d++){let ws=[a,b,c,d].map(x=>q(BigInt(x),2n)),W=sum(ws),D=add(pow(W,2),sum(ws.map(x=>sub(mul(Q(2),x),pow(x,2)))));assert(le(mul(Q(2),W),D),'Wilson symbol');count.wilson++}
for(let j=1;j<=9;j++)for(let k=1;k<=9;k++){let t=q(BigInt(j),BigInt(k)),delta=inv(pow(t,4)),r=pow(t,5);assert(eq(div(mul(inv(pow(delta,2)),pow(r,4)),pow(t,32)),delta)&&eq(mul(delta,r),t),'scale');count.scale+=2}
for(let L=1;L<=3;L++)for(let a=0;a<=L;a++)for(let b=0;b<=L;b++)for(let c=0;c<=L;c++)for(let d=0;d<=L;d++)for(let mu=0;mu<4;mu++){
let x=[a,b,c,d];if(x[mu]===L)continue;let word=[];for(let i=0;i<4;i++)for(let j=0;j<x[i];j++)word.push(i);word.push(mu);let pos=word.length-1,seen=new Set();while(pos>0&&word[pos-1]>mu){let nu=word[pos-1],base=[0,0,0,0];for(let j=0;j<pos-1;j++)base[word[j]]++;let key=mu+':'+nu+':'+base;assert(!seen.has(key),'distinct swap face');seen.add(key);assert(base[mu]<L&&base[nu]<L,'local square');[word[pos-1],word[pos]]=[word[pos],word[pos-1]];pos--}
assert(word.every((v,i)=>i===0||word[i-1]<=v)&&word.filter(v=>v===mu).length===x[mu]+1,'sorted lex');count.tree+=seen.size+1}
for(let k=2;k<=4;k++)for(let u=-2;u<=2;u++)for(let v=-2;v<=2;v++)for(let e=0;e<=3;e++){
let n=2*k,eps=q(BigInt(e),5n),vals=Array.from({length:k},(_,i)=>q(BigInt((u+i*v)%3),2n));
let A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{if(i===j)return zero;if(i>j)return zero;if(i%2===0&&j===i+1)return vals[i/2];return (i+j)%2?eps:neg(eps)}));for(let i=0;i<n;i++)for(let j=0;j<i;j++)A[i][j]=neg(A[j][i]);
let diff=abs(sub(pf(A),prod(vals))),C=one;for(let j=1;j<=2*k-1;j+=2)C=mul(C,Q(j));assert(le(diff,mul(C,eps)),'cross Wick bound');if(e===0)assert(eq(diff,zero),'exact factorization');count.wick++}
for(let q0=2;q0<=16;q0++)for(let j=1;j<=q0;j++){let d=q(BigInt(j),BigInt(q0)),V=Q(q0*q0),s=zero;for(let k=1;k<=q0;k++){let a=q(BigInt(k),BigInt(q0)),term=div(pow(d,2),mul(a,add(pow(a,2),pow(d,2))));s=add(s,mul(Q(k),term))}assert(le(div(s,V),mul(Q(4),d)),'counting tail control');count.tail++}
console.log(count,Object.values(count).reduce((a,b)=>a+b,0));
