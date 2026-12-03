
const Q=1n<<512n;
const fl=(a,b)=>{if(b<0n){a=-a;b=-b;}return a>=0n?a/b:-((-a+b-1n)/b);};
const cl=(a,b)=>-fl(-a,b);
const I=n=>[BigInt(n)*Q,BigInt(n)*Q], Z=I(0),O=I(1);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[1],-a[0]], sub=(a,b)=>add(a,neg(b));
const mn=a=>a.reduce((a,b)=>a<b?a:b),mx=a=>a.reduce((a,b)=>a>b?a:b);
function mul(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(mn(v),Q),cl(mx(v),Q)];}
function div(a,b){if(b[0]<=0n&&b[1]>=0n)throw Error('denom');const v=[fl(a[0]*Q,b[0]),fl(a[0]*Q,b[1]),fl(a[1]*Q,b[0]),fl(a[1]*Q,b[1])],w=[cl(a[0]*Q,b[0]),cl(a[0]*Q,b[1]),cl(a[1]*Q,b[0]),cl(a[1]*Q,b[1])];return [mn(v),mx(w)];}
const intdiv=(a,n)=>[fl(a[0],BigInt(n)),cl(a[1],BigInt(n))];
function sqroot(n){if(n<0n)throw Error('sqrt');if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let w=(q+n/q)>>1n;if(w>=q)return q;q=w;}}
const sqrt=a=>[sqroot(a[0]*Q),sqroot(a[1]*Q)+1n];
const sign=a=>a[0]>0n?1:a[1]<0n?-1:0;
function geom(d,atan){let x=div(O,I(d)), x2=mul(x,x), p=x,s=Z;for(let j=0;j<260;j++){const a=intdiv(p,2*j+1);s=j%2&&atan?sub(s,a):add(s,a);p=mul(p,x2);}const e=div(intdiv(p,521),sub(O,x2));return [s[0],s[1]+e[1]];}
const pi=sub(mul(I(16),geom(5,true)),mul(I(4),geom(239,true)));
const beta=add(mul(I(32),geom(3,false)),mul(I(8),geom(2,false)));
function cos(a){const aa=mul(a,a);let t=O,s=O;for(let j=1;j<=100;j++){t=intdiv(mul(t,aa),(2*j-1)*(2*j));s=j%2?sub(s,t):add(s,t);}const u=intdiv(mul(t,aa),201*202);return [s[0]-u[1],s[1]];}
function moments(b){const B=mul(I(2),b);if(B[1]>186n*Q)throw Error('tail stiffness');let raw=[], base=O,power=O;for(let k=0;k<=9;k++){let t=base,sum=t;for(let j=0;j<650;j++){t=intdiv(mul(mul(t,B),I(2*j+3)),2*(j+1)*(j+k+3));sum=add(sum,t);}const lost=cl(sum[1],10n**145n);raw.push(mul(power,[sum[0],sum[1]+lost*2n]));base=intdiv(mul(base,I(2*k+3)),2*(k+3));power=mul(power,B);}return raw.map(m=>div(m,raw[0]));}
function coeff(m){let H=Array.from({length:5},(_,i)=>Array.from({length:6},(_,j)=>j<5?m[i+j]:neg(m[i+5])));for(let i=0;i<5;i++){if(sign(H[i][i])!==1)throw Error('hankel pivot');for(let j=i+1;j<5;j++){let c=div(H[j][i],H[i][i]);for(let k=i+1;k<=5;k++)H[j][k]=sub(H[j][k],mul(c,H[i][k]));}}let a=[];for(let i=4;i>=0;i--){let x=H[i][5];for(let j=i+1;j<5;j++)x=sub(x,mul(H[i][j],a[j]));a[i]=div(x,H[i][i]);}return [...a,O];}
function hor(c,x){let y=c.at(-1);for(let k=c.length-2;k>=0;k--)y=add(mul(y,x),c[k]);return y;}
function nodes(c){const found=[];let x=0n,s=sign(hor(c,[x,x]));for(let j=1;j<=320;j++){let y=BigInt(j)*Q/8n,t=sign(hor(c,[y,y]));if(t===0)continue;if(t!==s){let l=x,h=y;for(let i=0;i<130;i++){const mid=(l+h)>>1n,sgn=sign(hor(c,[mid,mid]));if(sgn===0)break;if(sgn===s)l=mid;else h=mid;}if((h-l)*10n**36n>Q)throw Error('node width');found.push([l,h]);}x=y;s=t;}if(found.length!==5)throw Error('node count');return found;}
function weights(r,m){return r.map((y,i)=>{let p=[O],d=O;for(let j=0;j<5;j++)if(i!==j){const a=r[j],z=Array(p.length+1).fill(Z);for(let k=0;k<p.length;k++){z[k]=sub(z[k],mul(p[k],a));z[k+1]=add(z[k+1],p[k]);}p=z;d=mul(d,sub(y,a));}let v=Z;for(let k=0;k<5;k++)v=add(v,mul(p[k],m[k]));const w=div(v,d);if(sign(w)!==1||(w[1]-w[0])*10n**33n>Q)throw Error('weights');return w;});}
const num=n=>Number(n)/Number(Q);
function side(j){const s=cos(intdiv(mul(pi,I(j)),206)),b=mul(beta,sqrt(add(I(26),mul(I(10),s)))),m=moments(b),c=coeff(m),r=nodes(c),w=weights(r,m);const sum=w.reduce(add,Z);if(sum[0]>Q||sum[1]<Q)throw Error('weights sum');return {j,b:b.map(num),nodes:r.map(y=>sub(O,div(y,b)).map(num)),weights:w.map(a=>num(a[0]))};}

function expPositive(x){if(x[1] >=155n*Q)throw Error('exp cap');let t=O,sum=t;for(let k=1;k<=400;k++){t=intdiv(mul(t,x),k);sum=add(sum,t);}const tail=div(intdiv(mul(t,x),401),sub(O,intdiv(x,402)));return [sum[0],sum[1]+tail[1]];}
function phiPositive(b2){let t=O,sum=t;for(let k=1;k<=180;k++){t=intdiv(mul(t,b2),4*k*(k+1));sum=add(sum,t);}const tail=div(intdiv(mul(t,b2),4*181*182),sub(O,intdiv(b2,4*182*183)));return [sum[0],sum[1]+tail[1]];}
let ww=[];for(let j=1;j<=205;j++){const s=cos(intdiv(mul(pi,I(j)),206)),w=intdiv(mul(I(2),sub(O,mul(s,s))),206),b2=mul(mul(beta,beta),add(I(26),mul(I(10),s)));const e=expPositive(mul(mul(I(4),beta),add(O,s))),h=phiPositive(b2);ww.push(mul(mul(w,e),mul(h,h)));}
const total=ww.reduce(add,Z);const norm=ww.map(x=>div(x,total));


const AP=JSON.parse(require('fs').readFileSync(0,'utf8'));
const d=sub(...[AP["0:1,0,0"][0],AP["0:1,0,0"][2]].map(a=>a.map(x=>BigInt(x)<<(512n-96n))));
const b=mul(I(6),beta);
function bes(n){let u=O;for(let j=1;j<=n;j++)u=intdiv(mul(u,intdiv(b,2)),j);const b2=intdiv(mul(b,b),4);
let sum=u;for(let j=1;j<=220;j++){u=intdiv(mul(u,b2),j*(j+n));sum=add(sum,u);}
let rem=div(intdiv(mul(u,b2),221*(221+n)),sub(O,intdiv(b2,222*(222+n))));
return [sum[0],sum[1]+rem[1]];}
const m4=div(mul(I(15),bes(4)),mul(mul(b,b),bes(1)));
const m2=add(div(mul(I(3),bes(3)),mul(b,bes(1))),mul(mul(I(4),mul(d,add(O,d))),m4));
const tr=r=>{const r2=mul(r,r),u=sqrt(sub(O,r2)),L=add(O,mul(mul(I(4),mul(d,add(O,d))),r2));return [mul(mul(u,r2),L),mul(mul(u,r2),r2)];};
let t1=tr(div(O,I(5))),t2=tr(div(I(2),I(5)));
const de=sub(mul(t1[0],t2[1]),mul(t2[0],t1[1]));
const rw=[div(sub(mul(m2,t2[1]),mul(m4,t2[0])),de),div(sub(mul(t1[0],m4),mul(t1[1],m2)),de)];
const x1=div(sqrt(sub(I(5),mul(I(2),sqrt(div(I(10),I(7)))))),I(3)),x2=div(sqrt(add(I(5),mul(I(2),sqrt(div(I(10),I(7)))))),I(3));
const w1=div(add(I(322),mul(I(13),sqrt(I(70)))),I(1800)),w2=div(sub(I(322),mul(I(13),sqrt(I(70)))),I(1800)),w0=div(I(64),I(225));
const tail=norm.slice(70).reduce(add,Z);if(tail[1]*10n**23n>4714n*Q)throw Error('central pruning');
const D=Array.from({length:205},(_,i)=>{const j=i+1,r=side(j),ct=cos(intdiv(mul(pi,I(j)),206));return [(num(ct[0])+num(ct[1]))/2,0,r.b[0],r.nodes.map(x=>x[0]),r.weights];});
const AZ=Array.from({length:10},(_,k)=>{let t=intdiv(mul(pi,I(k)),5);return [cos(t),cos(sub(intdiv(pi,2),t))];});

const BW=[];
for(let j=1;j<=205;j++){const s=cos(intdiv(mul(pi,I(j)),206)),w=intdiv(mul(I(2),sub(O,mul(s,s))),206),b2=mul(mul(beta,beta),add(I(26),mul(I(10),s)));
   BW.push(mul(w,mul(expPositive(mul(mul(I(5),beta),add(O,s))),phiPositive(b2))));
}
const sumB=BW.reduce(add,Z),normB=BW.map(w=>div(w,sumB)),tailB=normB.slice(70).reduce(add,Z);
if(tailB[1]*10n**18n>Q)throw Error('sink pruning');
const mid=a=>(num(a[0])+num(a[1]))/2;
const data=[AP,D.slice(0,70),norm.slice(0,70).map(mid),normB.slice(0,70).map(mid),[neg(x2),neg(x1),Z,x1,x2].map(mid),[w2,w1,w0,w1,w2].map(mid),AZ.map(row=>row.map(mid)),num(tailB[1])];
console.log(JSON.stringify(data));
