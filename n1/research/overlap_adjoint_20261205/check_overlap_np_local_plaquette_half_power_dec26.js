const L=10n**32n;
const fl=(a,b)=>{if(b<0n){a=-a;b=-b}let q=a/b;return a<0n&&a%b!==0n?q-1n:q};
const ce=(a,b)=>-fl(-a,b);
const I=n=>[BigInt(n)*L,BigInt(n)*L];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[1],-a[0]], sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(c.reduce((x,y)=>x<y?x:y),L),ce(c.reduce((x,y)=>x>y?x:y),L)]};
const div=(a,b)=>{if(b[0]<=0n&&b[1]>=0n)throw Error("zero");let q=[],u=[];for(let x of a)for(let y of b){q.push(fl(x*L,y));u.push(ce(x*L,y))}return [q.reduce((x,y)=>x<y?x:y),u.reduce((x,y)=>x>y?x:y)]};
const sq=a=>{let a0=a[0]*a[0],a1=a[1]*a[1],m=a[0]<=0n&&a[1]>=0n?0n:a0<a1?a0:a1,M=a0>a1?a0:a1;return [fl(m,L),ce(M,L)]};
function isq(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const sqrt=a=>{if(a[0]<0n)throw Error("negative sqrt");let l=isq(a[0]*L),u=isq(a[1]*L);return [l,u*u===a[1]*L?u:u+1n]};
let q=sqrt(I(2)), c1=div(sqrt(add(I(2),q)),I(2)), c2=div(q,I(2)), c3=div(sqrt(sub(I(2),q)),I(2));
let table=[I(1),c1,c2,c3,I(0),neg(c3),neg(c2),neg(c1),I(-1),neg(c1),neg(c2),neg(c3),I(0),c3,c2,c1];
const cs=m=>table[((m%16)+16)%16], sn=m=>cs(4-m);
function fpp(ms){
  let ss=ms.map(sn),cc=ms.map(cs),B=I(-1),sumsq=I(0);
  for(let j=0;j<4;j++){B=add(B,sub(I(1),cc[j]));sumsq=add(sumsq,sq(ss[j]))}
  let B1=ss[0],B2=cc[0],A=add(sq(B),sumsq),
      A1=mul(I(2),add(mul(B,B1),mul(ss[0],cc[0]))),
      A2=mul(I(2),add(add(sq(B1),mul(B,B2)),sub(sq(cc[0]),sq(ss[0])))),
      R=sqrt(A),R1=div(A1,mul(I(2),R)),
      R2=sub(div(A2,mul(I(2),R)),div(sq(A1),mul(I(4),mul(A,R)))),T=add(R,B);
  return add(sub(sub(div(add(R2,B2),T),sq(div(add(R1,B1),T))),div(R2,R)),sq(div(R1,R)));
}
function bpp(ms){let P=I(0);for(let m of ms)P=add(P,mul(I(2),sub(I(1),cs(m))));return sub(div(mul(I(2),cs(ms[0])),P),div(mul(I(4),sq(sn(ms[0]))),sq(P)))}
let F=I(0),B=I(0);
for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++)for(let d=0;d<8;d++){
  F=add(F,fpp([a,b,c,d].map(k=>2*k+1)));
  if(a+b+c+d!==0)B=add(B,bpp([a,b,c,d].map(k=>2*k)));
}
let D=sub(F,B);if(!(100n*D[0]>43n*L && 100n*D[1]<44n*L))throw Error("certificate failed");

