const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero divisor");let g=gcd(n,d)*(d<0n?-1n:1n);return [n/g,d/g]};
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>sub(a,b)[0]===0n, ge=(a,b)=>sub(a,b)[0]>=0n;
const z=q(0),o=q(1),I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?o:z)),t=A=>A[0].map((_,i)=>A.map(r=>r[i])),dot=(v,w)=>v.reduce((s,x,i)=>add(s,mul(x,w[i])),z),mv=(A,v)=>A.map(r=>dot(r,v)),mm=(A,B)=>t(t(B).map(v=>mv(A,v))),vec=(a,b,f)=>a.map((x,i)=>f(x,b[i])),mat=(A,B,f)=>A.map((v,j)=>vec(v,B[j],f)), scale=(v,s)=>v.map(x=>mul(x,s));
function sol(A,r){let M=A.map((row,i)=>[...row,r[i]]),n=M.length;for(let i=0;i<n;i++){let k=M.findIndex((row,j)=>j>=i&&!!row[i][0]);if(k<0)return null;[M[i],M[k]]=[M[k],M[i]];M[i]=M[i].map(x=>div(x,M[i][i]));for(let j=0;j<n;j++)if(j!==i)M[j]=vec(M[j],scale(M[i],M[j][i]),sub)}return M.map(r=>r[n]);}
const sq=x=>mul(x,x);
let port=0,tested=0,singD=0,off=0, zero=0;
function ok(x){if(!x)throw Error('failed');tested++;}
for(let seed=1;seed<=180;seed++){
let n=6,R=I(n),detZero=seed%4===0;
if(detZero){R[0][0]=q(-1);R[1][1]=q(-1)}
for(let l=0;l<5;l++){
let i=(seed+l)%n,j=(seed+l+1+l%2)%n;
let u=q((seed+l*3)%7+1,5),d=add(o,sq(u)),c=div(sub(o,sq(u)),d),s=div(add(u,u),d),T=I(n);T[i][i]=T[j][j]=c;T[i][j]=neg(s);T[j][i]=s;
R=detZero?mm(mm(T,R),t(T)):mm(T,R);
}
let D=mat(I(n),R,(a,b)=>div(add(a,b),q(2))),Q=I(n).map((r,i)=>i<4?r:r.map(()=>z)),a=q(1+seed%5,7);
let M=mat(D,Q,(v,w)=>add(v,mul(a,w)));let v=Array.from({length:n},(_,i)=>q(((13*i+seed)%11)-5,3)),y=Array.from({length:n},(_,i)=>q(((i*3+seed*5)%17)-8,5));
if(seed%23===0)y=y.map(()=>z);
let f=mv(Q,v),r=vec(f,mv(t(D),y),add),e=sol(M,r);if(!e)continue;
if(detZero)singD++;if(r.slice(4).some(x=>x[0]))off++;if(!dot(y,y)[0])zero++;
const x=mv(Q,e),h=mv(D,e),xs=dot(x,x),ys=dot(y,y),p=dot(f,f);
ok(eq(dot(e,r),add(dot(h,h),mul(a,xs))));
ok(eq(dot(e,r),add(dot(x,f),dot(h,y))));
let L=sub(mul(a,xs),div(ys,q(4)));
ok(ge(z,L)||ge(mul(xs,p),sq(L)));
let w=dot(r,e),normx=mul(a,xs);
ok(ge(add(div(p,a),ys),w));ok(ge(w,normx));
const e0=sol(M,f),T=mv(Q,e0),b=vec(f,scale(T,mul(q(2),a)),sub),out=mv(D,e0);
if(!eq(sub(dot(f,f),dot(b,b)),mul(mul(q(4),a),dot(out,out))))throw Error('port');port++;
}
console.log(JSON.stringify({checks:tested+port,energy_checks:tested,port_checks:port,exact_solutions:tested/5,singular_D:singD,residual_with_off_space:off,zero_Dstar_witness:zero}));
