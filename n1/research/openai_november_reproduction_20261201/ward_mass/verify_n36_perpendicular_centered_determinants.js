#!/usr/bin/env node
// Independent exact interval assembly for N36 centered determinants.
const Q=10n**18n;
function decimal(s){
  const neg=s[0]==="-"; if(neg)s=s.slice(1);
  const [a,b=""]=s.split(".");
  if (b.length>18)throw Error("scale");
  return (neg?-1n:1n)*BigInt((a||"0")+b.padEnd(18,"0"));
}
const flo=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),cei=(a,b)=>-flo(-a,b);
const neg=([a,b])=>[-b,-a], sum=([a,b],[c,d])=>[a+c,b+d], dif=(a,b)=>sum(a,neg(b));
const rat=([a,b],n,d)=>n<0n?rat(neg([a,b]),-n,d):[flo(n*a,d),cei(n*b,d)];
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const mul=([a,b],[c,d])=>{const T=[a*c,a*d,b*c,b*d];return [flo(T.reduce(min),Q),cei(T.reduce(max),Q)];};

// For this N36 fixture raw rows use units 1e-25.
const box=(s,e)=>[decimal(s)-decimal(e),decimal(s)+decimal(e)];
const pair=(a,b,e)=>[box(a,e),box(b,e)];
const E11=pair("1.639988472444",".041394907403",".215000000001");
const B11=pair("25.976805176949","33.470322735968",".540000000001");
const E12=pair("9.754843075244","5.418781848896",".165000000001");
const B12=pair("-.395489667179",".012215442566",".350000000001");
const E13=pair("-.324622859735","-.007117080011",".060000000001");
const [b,c]=B11.map(a=>rat(a,-1n,2n)),[t,u]=E13.map((a,i)=>rat(dif(a,E11[i]),1n,2n)),[g,h]=E12.map((a,i)=>sum(a,B12[i]));
const P=rat(dif(mul(b,u),mul(c,t)),2n,1n), D=rat(sum(mul(g,u),mul(h,t)),-2n,1n);
function guard(I,a,b){
 if(I[0]<decimal(a)||I[1]>decimal(b)) throw Error("interval guard");
 return I.map(a=>Number(a)/Number(Q));
}
console.log("perpendicular N36 P/delta in raw 1e-50 units",guard(P,"-41.2","-23.4"),guard(D,"6.06","16.6"));
