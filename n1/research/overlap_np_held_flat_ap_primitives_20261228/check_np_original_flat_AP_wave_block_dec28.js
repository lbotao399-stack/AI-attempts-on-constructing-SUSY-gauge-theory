// Directed enclosure of the literal flat one-step AP alias/wave block.
// Parameters are the exact algebraic history; no fitted beta, gauge sample or
// proof of all Common delay thresholds is inferred from an example.
const buf=new ArrayBuffer(8),dv=new DataView(buf);
function up(x){if(Number.isNaN(x)||x===Infinity)return x;if(x===0)return Number.MIN_VALUE;dv.setFloat64(0,x);let b=dv.getBigUint64(0);dv.setBigUint64(0,x>0?b+1n:b-1n);return dv.getFloat64(0)}
const dn=x=>-up(-x);const I=x=>[x,x],A=(x,y)=>[dn(x[0]+y[0]),up(x[1]+y[1])],N=x=>[-x[1],-x[0]],S=(x,y)=>A(x,N(y));
function M(x,y){let z=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];return [dn(Math.min(...z)),up(Math.max(...z))]}
function D(x,y){if(y[0]<=0&&y[1]>=0)throw Error("division interval meets zero");return M(x,[dn(1/y[1]),up(1/y[0])])}
function sq(x){if(x[0]>=0)return [Math.max(0,dn(x[0]*x[0])),up(x[1]*x[1])];if(x[1]<=0)return sq(N(x));return [0,up(Math.max(x[0]*x[0],x[1]*x[1]))]}
function sqrtI(x){if(x[0]<0)throw Error("sqrt negative");let a=Math.sqrt(x[0]),b=Math.sqrt(x[1]);if(a>0)while(up(a*a)>x[0])a=dn(a);while(dn(b*b)<x[1])b=up(b);return [a,b]}
function pow(x,n){let y=I(1);while(n){if(n%2)y=M(y,x);n=Math.floor(n/2);if(n)x=sq(x)}return y}
function ataninverse(k){let x=D(I(1),I(k)),xx=sq(x),term=x,y=I(0);for(let j=0;j<30;j++){y=A(y,j%2?N(D(term,I(2*j+1))):D(term,I(2*j+1)));term=M(term,xx)}let e=up(term[1]/61);return A(y,[-e,e])}
const PI=S(M(I(16),ataninverse(5)),M(I(4),ataninverse(239)));
// sin/cos Taylor, |x|<=4. Bound omitted alternating term via interval recurrence.
function trig(x,cos){const xx=sq(x);if(Math.max(Math.abs(x[0]),Math.abs(x[1]))>4)throw Error("outside trig domain");let term=cos?I(1):x,y=term;
 for(let j=1;j<=28;j++){const a=cos?2*j-1:2*j,b=a+1;term=D(M(N(term),xx),I(a*b));y=A(y,term)}
 const a=cos?57:58,b=a+1;const next=D(M(N(term),xx),I(a*b));const e=up(Math.max(Math.abs(next[0]),Math.abs(next[1])));return A(y,[-e,e]);
}
const sin=x=>trig(x,false),cos=x=>trig(x,true);
// Directed log from dyadic scaling and positive atanh series.
function logNear(y){const t=D(S(I(y),I(1)),A(I(y),I(1))),t2=sq(t);let term=t,sum=I(0);
 for(let j=0;j<32;j++){sum=A(sum,D(term,I(2*j+1)));term=M(term,t2)}
 const tail=D(M(I(2),term),M(I(65),S(I(1),t2)));
 return A(M(I(2),sum),[0,Math.max(0,tail[1])]);
}
const LOG2=logNear(2);
function logPoint(x){if(!(x>0&&Number.isFinite(x)))throw Error("log positive");let y=x,k=0;while(y<1){y*=2;k--}while(y>=2){y/=2;k++}return A(logNear(y),M(I(k),LOG2))}
function logI(x){return [logPoint(x[0])[0],logPoint(x[1])[1]]}
function core(L,J,n0){
 if(!(L>=3&&J>=6&&n0>=96&&n0%4===0))throw Error("structural parameters");
 let k=L;while(k%3===0)k/=3;if(k!==1)throw Error("ratio power of 3");
 let m=J-1,p=D(PI,I(n0)),sinHalf=sin(D(p,I(2)));
 let q=[],s=[],c=[],filters=[],rmax=(L-1)/2;
 for(let l=-rmax;l<=rmax;l++){let t=D(A(p,M(I(2*l),PI)),I(L));q.push(t);s.push(sin(t));c.push(cos(t));filters.push(pow(sq(D(sinHalf,M(I(L),sin(D(t,I(2)))))),m))}
 let v=I(0),sumFilter=I(0),logFine=I(0),count=0;
 for(let a=0;a<L;a++)for(let b=0;b<L;b++)for(let d=0;d<L;d++)for(let e=0;e<L;e++){
  let ix=[a,b,d,e],kk=I(-1),ss=I(0),h=I(1);
  for(let j of ix){kk=A(kk,S(I(1),c[j]));ss=A(ss,sq(s[j]));h=M(h,filters[j])}
  const omega=sqrtI(A(sq(kk),ss));
  // Stable identity omega+k=ss/(omega-k) for k<0; AP momenta nonzero.
  const den=kk[1]<0?D(ss,S(omega,kk)):A(omega,kk);
  v=A(v,M(h,D(s[a],den)));sumFilter=A(sumFilter,h);logFine=A(logFine,M(I(3),logI(D(den,M(I(2),omega)))));count++;
 }
 v=D(v,I(L));let v2=M(I(4),sq(v));
 // D=-(1-P)P_+P; Wχ(D)= -2 v0 |v|²/(q_f (1+|v|²)^2), p=q_f(1,1,1,1).
 let W=N(D(M(I(2),M(v,v2)),M(p,sq(A(I(1),v2)))));
 // lambda_z log derivative per one coarse momentum: 6|v|²/(1+|v|²).
 let dlog=M(I(6),D(v2,A(I(1),v2)));
 const logLambdaPairContribution=M(I(2),A(logFine,M(I(3),logI(A(I(1),v2)))));
 return {L,J,n0,m,aliasCount:count,PI,p,v0:v,Wchi:W,dlogLambdaPerMomentum:dlog,logLambdaPairContribution,sumFilter};
}
// Minimal structural powers-of-three fixtures of the exact AP formula, not
// a declared physical selected schedule. n0=288 and 69984 pay explicit q_g<=e^-L for L=3,9.
for(const x of [[3,6,288],[3,7,288],[9,6,32*3**7]]){const z=core(...x);if(!(z.Wchi[0]>-1.01&&z.Wchi[1]<-.99))throw Error("wave principal fixture");console.log(JSON.stringify(z))}
